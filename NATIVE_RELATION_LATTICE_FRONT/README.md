# Native relation-lattice frontier

**Simon Suchan / randogelist — December 25, 2026**

A standalone Lean formalization of a finite-index counterpart of the native
frontier conservation law, together with an exact relation-lattice
determinant identity. The mathematical tools are standard (group-index
multiplication and Smith normal form).

## Theorems

Let \(W\le D\le D'\) and \(W\le W'\le D'\) be subgroups of an abelian
group, with the displayed indices finite. Define

\[
T=[D+W':W'],\qquad C=[D\cap W':W],\qquad A=[D':D+W'].
\]

The theorem \(\texttt{native\_index\_front}\) verifies the exact identities

\[
[D:W]=TC,\quad [D':W']=TA,\quad
[D':W']C=[D:W]A.
\]

For a finite abelian multiplicative group \(G\), let \(r_1,\dots,r_N\)
generate \(G\), and set

\[
E:\mathbb Z^N\to G,\quad E(v)=\prod_i r_i^{v_i},\qquad
K=\ker E.
\]

If every row of \(M\in\operatorname{Mat}_N(\mathbb Z)\) is a relation
and \(\det M\ne0\), write \(R=\operatorname{im}(M^{\mathsf T})\).
The stronger theorem \(\texttt{determinant\_eq\_card\_mul\_defect}\)
establishes

\[
\boxed{|\det M|=|G|\,[K:R].}
\]

In particular, for \(G=(\mathbb Z/n\mathbb Z)^\times\),

\[
\boxed{\varphi(n)\mid \det M.}
\]

This last corollary is exactly the formal statement of
[MO-512051](https://lefttosolve.com/p/mo-512051). The restricted
statement is a known result, and a proof already exists on the
[Left To Solve upstream main branch](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-512051.lean).
This dossier records an independent native formalization and the
stronger exact index identities; it does not claim priority for
the restricted theorem or a solution of the broader original
Galois-field question. No duplicate PR is submitted.

## Lean source and certificate

- [Core.lean](Core.lean): actual source, containing the complete proof
  and seven explicit axiom audits.
- Native build: Lean **4.33.0**, project-vendored Mathlib 4.33.0.
- Leaner-01 R1: 3,000 jobs, exit code 0; all seven printed axiom
  lists contain exactly \(\texttt{propext}\), \(\texttt{Classical.choice}\)
  and \(\texttt{Quot.sound}\).
- Native source commit: \(\texttt{2384eaa48da26408884a6fe8d6092166928a41eb}\).
- [Native CI record](https://github.com/randogelist/test/actions/runs/51699521028/job/159817382659)
  (repository access may be required).

The source imports Mathlib modules only; no project-specific
theorem or additional mathematical axiom is imported.

## Independent replay

This folder includes a standalone Lake manifest configuration using the
official Mathlib v4.33.0 tag. The original verified run used the
project's native vendored build; this standalone configuration is
provided for independent replay and has not itself been executed in CI.

From this directory, with Lean/elan and network access installed:

    lake update
    lake exe cache get
    lake build Core

The `#print axioms` declarations at the end of Core.lean report the
dependencies of the certified theorem roots.
