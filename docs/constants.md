# Активные константы формата (§2.4, §1.3.7)

Единственный источник — `lattice-ast/src/core.rs`. `lat hash --domain constants`
печатает эту же таблицу из бинарника, а `lat audit-repo` сверяет её с этим файлом
(проверка `domain-constants`), чтобы документация и код не могли разойтись.

FORMAT_VERSION = 3
LOCK_FORMAT = 1
DOMAIN_CANON = LATTICE_V3_CANON
DOMAIN_WIRE = LATTICE_WIRE_V3
DOMAIN_SIG = LATTICE_LATB_SIG_V3
DOMAIN_PKG_TREE = LATTICE_PKG_TREE_V3
DOMAIN_LOCK_REQ = LATTICE_LOCK_REQ_V3
