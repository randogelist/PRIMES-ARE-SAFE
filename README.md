# A Lean-Checked Multiplication Lower Bound over Prime Fields

*Worldwide Monster Retirement Theorem*

Let $q$ be prime. A division-free straight-line program over $\mathbb F_q$ receives one field element and returns one field element. If it takes exactly two distinct values and uses $M$ multiplication instructions, then

$$
q-1 \le 2^M.
$$

The Lean declaration is [`ax06_binary_bound_native`](UNIVERSAL_PRIME_MONSTER_THEOREM/NATIVE_PACKAGE/AX_STRAIGHT_LINE_MULTIPLICATION_COUNT/supplication_02/NativeTransfer_uncompiled.lean#L36-L42) in the namespace `UniversalPrimeMonsterTheorem`.

## Application to prime recognition

For $q\ge 3$, consider the function that returns 1 when the least nonnegative representative of the input is prime and 0 otherwise. Its values at 0 and 2 differ. The two-value bound therefore gives at least $\lceil\log_2(q-1)\rceil$ multiplications. Over a prime field, repeated addition implements multiplication by a fixed scalar. The lower bound thus also applies to the number of nonscalar multiplications.

This application is a paper corollary of the Lean theorem. The bound measures arithmetic operations on a single residue. It gives no lower bound for integer factorization or for general bit algorithms.

## Proof and formal statements

The [program model](UNIVERSAL_PRIME_MONSTER_THEOREM/NATIVE_PACKAGE/CORE/supplication_02/Circuits.lean) retains earlier registers. Each multiplication, including the instruction that squares and subtracts two, increases the count by one. The polynomial in every register has degree at most $2^M$.

If a polynomial $F$ has $s\ge2$ values, choose an image value $a$ and form the product of $F-b$ over the other image values $b$. This polynomial vanishes off the fibre of $a$ and takes a fixed nonzero value there. The fibre has between 1 and $q-1$ elements, so the sum of the product over the field is nonzero. Every polynomial of degree below $q-1$ has zero sum. Consequently

$$
q-1\le (s-1)\deg F\le (s-1)2^M.
$$

The [package statement](UNIVERSAL_PRIME_MONSTER_THEOREM/Target_Theorem.lean) combines the degree, expression-depth and shared-register bounds with sharpness results for degree and depth. The [replacement root](UNIVERSAL_PRIME_MONSTER_THEOREM/NATIVE_PACKAGE/ReplacedAxiomsRoot_uncompiled.lean) proves `UNIVERSAL_PRIME_MONSTER_THEOREM_replaced_axioms_native` under `[Fact q.Prime]`. The [work check](UNIVERSAL_PRIME_MONSTER_THEOREM/NATIVE_PACKAGE/ReplacedAxiomsWorkCheck_uncompiled.lean) applies the declarations and requests their axiom lists.

## Reproducing the work check

With Elan and Git available, run these commands from the repository root in a Lean environment.

```sh
lake update
lake exe cache get
lake build +UNIVERSAL_PRIME_MONSTER_THEOREM.NATIVE_PACKAGE.ReplacedAxiomsWorkCheck_uncompiled:leanArts
```

The cache step is optional. The project pins Lean 4.33.0 and [Mathlib at db584cd6](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).

## Verification record

On 8 December 2026 the native work check passed for the source revision `717720486a22c3781498d52732963a0cf9308425`. The recorded axiom list for the replacement root contains `propext`, `Classical.choice` and `Quot.sound`. The original module names, including the historical suffix `_uncompiled`, are preserved.

This distribution contains the 46 project modules reachable from the work check, totalling 1,189 lines. It replaces the original local dependency path with a public Mathlib pin. The standalone build is pending verification. The historical result covers the named work check. Final certification and replay of the separate flattened export remain unverified.
