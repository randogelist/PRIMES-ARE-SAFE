# MO-438294 — certified Schanuel specialization

**Status:** the reduction is kernel-checked; the unconditional public-donor replay is pending.

**Target:** [Left To Solve MO-438294](https://lefttosolve.com/p/mo-438294), originally [MathOverflow question 438294](https://mathoverflow.net/questions/438294).

For every squarefree integer \(d\ge 2\), the target asserts

\[
\operatorname{AlgInd}_{\mathbb Q}\bigl(\pi,e^{i\pi\sqrt d}\bigr).
\]

## Mathematical reduction

Put \(z=(i\pi\sqrt d,i\pi)\), \(w=e^{i\pi\sqrt d}\),
\(K=\mathbb Q(\pi,w)\), and let \(E\) be the relative algebraic closure of \(K\) in \(\mathbb C\).
The squarefree hypothesis implies \(\sqrt d\notin\mathbb Q\), hence \(z\) is rationally linearly independent. Both coordinates of \(z\) and their exponentials lie in \(E\): \(i,\sqrt d\) are algebraic, \(w\in K\), and \(e^{i\pi}=-1\).

The Schanuel inequality therefore implies
\[
2\le\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z,e^z)
\le\operatorname{trdeg}_{\mathbb Q}E
=\operatorname{trdeg}_{\mathbb Q}K\le2.
\]

Thus the two displayed generators of \(K\) are algebraically independent. The implication from Schanuel is already noted in the original problem; the contribution here is its Lean formalization, not discovery of the implication.

## Certified native result

Source: [SCHANUEL/MO438294.lean](SCHANUEL/MO438294.lean).
The native theorem `MO438294.MO_438294_from_schanuel` has the explicit type
`MO438294.SchanuelInput → MO438294.endpoint`. No Schanuel axiom is declared.

Native Leaner-01 run 51692404459, job 159793868235, source revision
`8d95824ac37f1bd32dd99f389465cba28f18d3d6`, Lean 4.33.0:
2,994 jobs, exit code 0. [CI record](https://github.com/randogelist/test/actions/runs/51692404459/job/159793868235) (repository access may be required).

The four explicit `#print axioms` checks (irrationality, rational linear independence, field-rank independence, and the reduction) each returned exactly:
`propext`, `Classical.choice`, `Quot.sound`.

An axiom audit verifies the proof of the implication, not the discharge of its explicit Schanuel input.

## Public donor and remaining replay

The external theorem is credited to **OpenAI**, not to this repository:
`OAI.NumberTheory.Transcendence.schanuel`, openai/math commit `0a7d702ba75d`,
Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
See [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/schanuel/).

[SCHANUEL/MO438294ExternalOAI_uncompiled.lean](SCHANUEL/MO438294ExternalOAI_uncompiled.lean)
is the prepared unconditional wrapper. It genuinely imports the external theorem,
rather than adding an axiom. It has not been compiled against that compatible source tree.

To replay, use a checkout of the pinned donor with its original build and dependency
lock, put the two files in a `SCHANUEL/` directory, and compile the native receiver
and external wrapper under the donor's toolchain and Mathlib. Audit the final
`MO_438294` declaration. The native pass above is not a claim that the external
replay or the Left To Solve checker has accepted the final theorem.

This record is a formalized reduction and supporting result, not a submission claiming
a newly solved open problem.
