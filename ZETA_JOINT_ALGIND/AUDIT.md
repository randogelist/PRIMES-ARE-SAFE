# Native verification record

- Date/time (UTC): 2026-12-24 21:30:26.
- Source commit: `1e02fc558cccba27f9cb3ea158cb6afe35264a99`.
- Requested module: `+FDSP2_HYPERTRANSCENDENCE.Spine.ZetaJoint:leanArts`.
- Worker: Leaner-01.
- Native build completion: 3744 jobs, exit code 0.
- CI run/job identifiers: 51670255218 / 159720734142 (original research CI; access may be restricted).

The original job emitted these four transitive axiom lists (line breaks normalized):

```
'NumberTheory.FrontdoorSpecialisation2.Hyper.ordinary_with_argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberTheory.FrontdoorSpecialisation2.Hyper.zeta_ordinary_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberTheory.FrontdoorSpecialisation2.Hyper.ZETA_JOINT_ALGIND_GERMS' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberTheory.FrontdoorSpecialisation2.Hyper.ZETA_JOINT_ALGIND' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3744 jobs).
```

This is a readout from a native job whose exact source revision and exit code were checked. It is not a digitally signed certificate or an independent public replay. The actual theorem and its complete project-module import closure are included. Public replay is pending; the proposed public Mathlib dependency is pinned to `db584cd6d46c92f209a44c0f1c829460d327499d`. Four direct dependency source files (LSeries.Dirichlet, DirichletCharacter.Basic, AlgebraicIndependent.AlgebraicClosure and IteratedDeriv.Lemmas) were compared with the native vendor source and matched by Git blob ID.
