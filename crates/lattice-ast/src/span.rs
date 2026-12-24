//! Source locations and the source map (SPEC §1.1, §15.1).

use std::fmt;

/// A half-open byte range into the original source text.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const fn new(start: u32, end: u32) -> Span {
        Span { start, end }
    }
    pub const fn dummy() -> Span {
        Span { start: 0, end: 0 }
    }
    pub fn join(self, other: Span) -> Span {
        Span {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
    pub fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }
    pub fn is_empty(self) -> bool {
        self.end <= self.start
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

/// 1-based line/column position (columns count Unicode scalar values, not bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Loc {
    pub line: u32,
    pub col: u32,
}

/// A single source file plus the line index needed to turn spans into `Loc`s.
#[derive(Clone, Debug, Default)]
pub struct SourceFile {
    pub name: String,
    pub text: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    pub fn new(name: impl Into<String>, text: impl Into<String>) -> SourceFile {
        let text = text.into();
        let mut line_starts = vec![0u32];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i as u32 + 1);
            }
        }
        SourceFile {
            name: name.into(),
            text,
            line_starts,
        }
    }

    pub fn loc(&self, offset: u32) -> Loc {
        let offset = offset.min(self.text.len() as u32);
        let line = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line];
        let chunk = &self.text[line_start as usize..offset as usize];
        Loc {
            line: line as u32 + 1,
            col: chunk.chars().count() as u32 + 1,
        }
    }

    pub fn line_text(&self, line1: u32) -> &str {
        let idx = (line1 as usize).saturating_sub(1);
        if idx >= self.line_starts.len() {
            return "";
        }
        let start = self.line_starts[idx] as usize;
        let end = self
            .line_starts
            .get(idx + 1)
            .map(|e| *e as usize)
            .unwrap_or(self.text.len());
        self.text[start..end].trim_end_matches(['\n', '\r'])
    }
}

/// The collection of files belonging to one compilation.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    pub files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> SourceMap {
        SourceMap::default()
    }

    pub fn add(&mut self, name: impl Into<String>, text: impl Into<String>) -> usize {
        self.files.push(SourceFile::new(name, text));
        self.files.len() - 1
    }

    pub fn file(&self, idx: usize) -> Option<&SourceFile> {
        self.files.get(idx)
    }

    /// `file:line:col` for a span in file `idx`.
    pub fn render(&self, idx: usize, span: Span) -> String {
        match self.files.get(idx) {
            Some(f) => {
                let loc = f.loc(span.start);
                format!("{}:{}:{}", f.name, loc.line, loc.col)
            }
            None => format!("<unknown>:{}", span.start),
        }
    }

    /// `file:line` prefix used by CEGSS (§15.1).
    pub fn render_line(&self, idx: usize, span: Span) -> String {
        match self.files.get(idx) {
            Some(f) => {
                let loc = f.loc(span.start);
                format!("{}:{}", f.name, loc.line)
            }
            None => "<unknown>:0".to_string(),
        }
    }
}
