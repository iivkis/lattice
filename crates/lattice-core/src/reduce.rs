//! Ordered reduction shape shared by source lowering and both execution backends.

use lattice_ast::core::ReduceOrder;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReduceStep {
    pub lhs: usize,
    pub rhs: usize,
    pub result: usize,
}

/// `Seq` is a left fold. `Tree` pairs adjacent values in each round and carries
/// an odd final value to the next round. Indices refer to the input values
/// followed by preceding results (`result = len + step_index`).
pub fn reduction_plan(len: usize, order: ReduceOrder) -> Option<Vec<ReduceStep>> {
    if len == 0 {
        return None;
    }
    if len == 1 {
        return Some(Vec::new());
    }
    let mut steps = Vec::with_capacity(len - 1);
    match order {
        ReduceOrder::Seq => {
            for rhs in 1..len {
                steps.push(ReduceStep {
                    lhs: if rhs == 1 { 0 } else { len + rhs - 2 },
                    rhs,
                    result: len + rhs - 1,
                });
            }
        }
        ReduceOrder::Tree => {
            let mut current: Vec<usize> = (0..len).collect();
            while current.len() > 1 {
                let mut next = Vec::with_capacity(current.len().div_ceil(2));
                for pair in current.chunks(2) {
                    if pair.len() == 2 {
                        let result = len + steps.len();
                        steps.push(ReduceStep {
                            lhs: pair[0],
                            rhs: pair[1],
                            result,
                        });
                        next.push(result);
                    } else {
                        next.push(pair[0]);
                    }
                }
                current = next;
            }
        }
    }
    Some(steps)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tree_plan_preserves_pairwise_index_order() {
        let steps = reduction_plan(5, ReduceOrder::Tree).unwrap();
        let pairs: Vec<(usize, usize)> = steps.iter().map(|s| (s.lhs, s.rhs)).collect();
        assert_eq!(pairs, vec![(0, 1), (2, 3), (5, 6), (7, 4)]);
        assert_eq!(steps.last().unwrap().result, 8);
    }
}
