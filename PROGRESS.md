# PROGRESS — Mertens bounds in Rocq

Read this first when resuming. Newest state at the top of each section.

## Decisions (made without Harald, who was asleep)

- `mertens-lean.zip` missing: everything written from scratch (see NOTICE.md).
- Laptop has 12 threads / 31 GB, shared with a Lean build (zeta-cert-main, Count10000, 2 processes of
  ~4.5 GB) and its Comparator run afterwards. Budget per the handover: 8 threads, 10 GB.
- No sudo: opam 2.3.0 binary in `~/.local/bin`, switch `rocq` (OCaml 5.3.0), repos default +
  rocq-released. Log: `~/Documents/lean/.rocq-install.log`.

## Done

## Running

- Rocq + mathcomp install (opam).

## Next
