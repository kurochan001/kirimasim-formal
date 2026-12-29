# `informal-kind` Design

Provides a standalone engine crate facade over `KInduction` and `KindIc3` following the uniform `engines/<family>/<short>/` contract ([RFC-000](../../../docs/rfcs/RFC-000-svmeta-and-engine-layout.md)). Every `SAFE` verdict emits a certified $k$-induction or stutter-collapsed $k=1$ Certifaiger witness checked by `informal-cert`.
