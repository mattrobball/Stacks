module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedAlgebras
public import StacksCore.Tactic.StacksAttribute

/-!
# The free graded module on a sheaf of graded sets

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of `ℤ`-graded `R`-algebras. A
*sheaf of graded sets* is a sheaf of sets `S` together with a morphism `deg : S ⟶ underline ℤ`
to the constant sheaf of integers. The *free graded `A`-module* `A[S]` on `S` has, in total
degree `n`, the sheafification of the presheaf

`U ↦ ⨁_{s ∈ S(U), deg s = i} s · A^{n - i}(U)`

and it is characterized by having one homogeneous generator of degree `n` for every local
section of `S` of degree `n`.

This file builds that presentation, its sheafification, the graded `A`-module structure on the
result, the canonical generators, and the universal property: a family of homogeneous
generators in an arbitrary graded `A`-module extends uniquely to a homomorphism out of `A[S]`.

## Main definitions

* `Stacks.SheafOfGradedSets` is a sheaf of graded sets on a site, and
  `Stacks.SheafOfGradedSets.HasDegree S U s n` says that the local section `s` has degree `n`,
  i.e. that its degree is the image of the constant integer `n` in the constant sheaf.
* `Stacks.SheafOfGradedSets.Index S U` is the index set of the presentation: pairs of an
  integer `i` and a local section of degree `i`.
* `SheafOfModules.coeffSections S X n U` is the degreewise direct sum
  `⨁_{s} s · X^{n - deg s}(U)` for an arbitrary family of coefficients
  `X : ℤ → SheafOfModules R`, `SheafOfModules.coeffOf` its inclusion of one summand,
  `SheafOfModules.coeffPres S X n` the presheaf of modules these assemble into,
  `SheafOfModules.coeffPiece S X n` its sheafification and `SheafOfModules.coeffUnit S X n`
  the canonical morphism to it.
* `SheafOfModules.freeSections A S n U` is the degreewise direct sum
  `⨁_{s} s · A^{n - deg s}(U)`, `SheafOfModules.freeOf` is its inclusion of one summand, and
  `SheafOfModules.freePres A S n` is the presheaf of modules these assemble into.
* `SheafOfModules.freePiece A S n` is the sheafification of `freePres A S n`, and
  `SheafOfModules.freeUnit A S n` the canonical morphism to it.
* `SheafOfModules.presAct` and `SheafOfModules.freeActBilin` are the action of a homogeneous
  section of `A` on the presentation and on its sheafification.
* `SheafOfModules.freeGradedModule A S` is the free graded `A`-module `A[S]`, and
  `SheafOfModules.freeGenerator` its family of canonical generators.
* `SheafOfModules.GradedGeneratorFamily S M` is a restriction-compatible family of homogeneous
  sections of a graded module indexed by a sheaf of graded sets.
* `SheafOfModules.liftHom` is the homomorphism out of `A[S]` determined by such a family.
* `SheafOfModules.FreeGradedModuleData` packages a free graded module with its presentation,
  its generators, its universal property and its closed-generator differential, and
  `SheafOfModules.freeGradedModuleData` is the one built here.
* `SheafOfModules.dPres` is the differential of the presentation when `A` carries a
  differential: the generators are closed, so the Leibniz rule forces
  `d (s · a) = (-1)^{deg s} s · d a`, and `SheafOfModules.dPresHom` is it as a morphism of
  presheaves of modules.
* `SheafOfModules.freeD` is the differential of `A[S]`, the unique extension of `dPres` to the
  sheafification, `SheafOfModules.freeComplex` the resulting cochain complex and
  `SheafOfModules.freeDGModule` the free differential graded `D`-module `D[S]`.
* `SheafOfModules.postcompBilin` post-composes a bilinear map of presheaves of modules with a
  morphism out of its target, and `SheafOfModules.GradedModule.app_castHom`,
  `SheafOfModules.GradedModule.smul_sectionRestrict`,
  `SheafOfModules.GradedAlgebra.mul_castHom_left` are the transport lemmas the degree
  bookkeeping needs.

## Main results

* `SheafOfModules.freeActBilin_one` and `SheafOfModules.freeActBilin_assoc` are the unit and
  associativity laws of the action, so that `freeGradedModule A S` is a graded `A`-module.
* `SheafOfModules.freeGeneratorSection_eq` and `SheafOfModules.freeUnit_freeOf` identify the
  generators inside the presentation and show that every summand `s · a` of the presentation is
  the generator of `s` acted on by `a`.
* `SheafOfModules.freeActBilin_generator` computes the action of `A` on a generator.
* `SheafOfModules.liftHom_generator` and `SheafOfModules.freeGradedModule_hom_ext` are the two
  halves of the universal property: a homomorphism out of `A[S]` can be prescribed arbitrarily
  on the generators, and is determined by its values there.
* `SheafOfModules.dPres_dPres` says the differential of the presentation is square-zero, and
  `SheafOfModules.dPres_presAct` is its Leibniz rule.
* `SheafOfModules.freeD_freeD` and `SheafOfModules.freeD_freeActBilin` are the square-zero law
  and the Leibniz rule of the differential of `A[S]`, and
  `SheafOfModules.freeD_freeGeneratorSection` says every canonical generator is closed, which
  is what pins the differential down.
* `SheafOfModules.forgetToGradedModule_freeDGModule` says the graded module underlying `D[S]`
  **is** `A[S]`, where `A` is the graded algebra underlying `D` — the pieces and the action
  agree on the nose, not merely up to isomorphism. Its two halves are
  `SheafOfModules.freeDGModule_piece` and `SheafOfModules.freeDGModule_mul_app`.
* `SheafOfModules.freePiece_hom_ext`: a morphism out of a piece of `A[S]` into a sheaf of
  modules is determined by its restriction to the presentation.
* `SheafOfModules.freeGradedModuleData` is the tagged statement: it *exhibits* the free
  graded `A`-module on `S`, with everything that characterizes it, rather than asserting
  that one exists.

## Implementation notes

The base is an arbitrary sheaf of rings `R` on an arbitrary site rather than the structure
sheaf of a ringed site, and the universes of the site, the ring, the pieces of the algebra and
the values of the sheaf of graded sets are independent. The module universe of `A[S]` is
**forced**, not chosen: the sections of the presentation are a direct sum indexed by a type in
`Type w` with summands in `Type a`, so they live in `Type (max w a)` and nowhere smaller. No
universe is specialized anywhere below.

The action of `A` on the sheafification is obtained from the action on the presentation by
`Stacks.BilinearMap.extend`: a bilinear map into a *sheaf* extends uniquely along a locally
bijective morphism, and `PresheafOfModules.toSheafify` is locally bijective. This is why the
file needs `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` at
the module universe, and nothing more: no abelian structure on `SheafOfModules R`, and no
colimits of sheaves of modules. These are exactly the hypotheses under which
`PresheafOfModules.sheafification` exists. Sheafifying the action one variable at a time, rather
than through a tensor product, also keeps the three module universes independent.

Every law of the graded module whose two sides live in propositionally but not definitionally
equal degrees is stated with `HEq`, and proved by transporting along `SheafOfModules.castHom` —
for the presentation, along the companion `SheafOfModules.freeCast`. The two are related by
`SheafOfModules.castHom_freeUnit`.

The presentation is built once, for an arbitrary family of coefficients
`X : ℤ → SheafOfModules R`, and `freeSections`, `freePres` and `freePiece` are that construction
at `X = A.piece`: nothing but the degreewise pieces of `A` enters the presentation, so the
generality is free, and it is the form in which a graded `A`-module `N` appears as the
coefficients of `N[S]`. `coeffSections` and `coeffOf` are `abbrev`s, so the two layers unfold
into one another and the free module's lemmas are the general ones applied at `A.piece`. No
action is constructed at the general level: a graded sheaf of modules carries none, and the
action of `A` on `A[S]` is the content of the rest of this file.

Two shapes of the same type recur and must be kept apart in *statements*: the sections of the
presentation are `freeSections A S n U` when written as a direct sum and
`↑((freePres A S n).obj U)` when written as sections of a presheaf of modules. They are
definitionally equal, so term-mode proofs never notice, but `rw` does: a goal mixing the two is
not type-correct at `implicit` transparency and `kabstract` refuses it. Accordingly the lemmas
that are rewritten with at the level of the presentation use the direct-sum spelling, the ones
rewritten with after sheafification use the presheaf spelling, and the proofs that cross the
boundary are written as `calc` chains of `Eq.trans` and `congrArg`. For the same reason
restriction maps appear as `Stacks.sectionRestrict`, whose target type is written plainly,
rather than as `PresheafOfModules.map`, whose target is a restriction of scalars.

The differential is built in two stages. On the presentation, `dPres` is square-zero,
`R`-linear, compatible with restriction and satisfies the Leibniz rule; the signs come from
`Int.negOnePow_add` over `j + (n - j) = n`, which is exactly the statement that the sign of a
generator and the sign of its coefficient multiply to the sign of the total degree. On the
sheafification, `freeD` is obtained from `dPres` through `PresheafOfModules.sheafifyHomEquiv'`
rather than by sheafifying a morphism functorially, so that `freeD_unit` — the identity
`freeD (freeUnit ζ) = freeUnit (dPres ζ)` — is available as the one computation rule; both the
square-zero law and the Leibniz rule are then transported across it, the former by
`freePiece_hom_ext` and the latter by `Stacks.eq_of_forall_lift` on local lifts, in the same
pattern as `freeActBilin_one` and `freeActBilin_assoc`.

The differential graded module is stated for `A = D.toGradedAlgebra` rather than for a graded
algebra `A` together with a proof `D.toGradedAlgebra = A`: the type
`DifferentialGradedModule D` does not mention `A` at all, so nothing is lost, and a consumer
holding such a proof obtains the general form by `subst`.

`FreeGradedModuleData` is a bundle because that is the shape of the source's statement: the free
graded module is characterized by the conjunction of all of these properties, and no proper subset
of them is the content of Tag 0FSF. Its individual fields are the named results above. The two
spellings of the presentation's sections — `freeSections A S n U` as a direct sum and
`(presentation n).obj U` as sections of a presheaf of modules — are related in the bundle by
`presentation_obj`, which for the free module built here is the identity `LinearEquiv.refl`;
likewise `piece_iso` is `Iso.refl`. Those two fields are therefore not slack in the statement: they
are what lets a *different* construction of the free module satisfy it.

## References

* [Stacks Project, Tag 0FSF](https://stacks.math.columbia.edu/tag/0FSF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits DirectSum

universe w t a v u w₁ w₂ w₃

namespace Stacks

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A sheaf of graded sets on a site: a sheaf of sets together with a degree morphism to the
constant sheaf of integers. -/
@[stacks 0FSF "sheaf_of_graded_sets"]
structure SheafOfGradedSets (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)] where
  /-- The underlying sheaf of sets. -/
  sheaf : Sheaf J (Type w)
  /-- The morphism assigning an integer degree to every local section. -/
  degree : sheaf ⟶ (constantSheaf J (Type w)).obj (ULift.{w} ℤ)

namespace SheafOfGradedSets

variable [HasWeakSheafify J (Type w)] (S : SheafOfGradedSets.{w} J)

/-- A local section has degree `n` when its degree is the image of the constant integer `n`. -/
abbrev HasDegree (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (n : ℤ) : Prop :=
  S.degree.hom.app U s =
    (toSheafify J ((Functor.const Cᵒᵖ).obj (ULift.{w} ℤ))).app U ⟨n⟩

/-- Having a given degree is preserved by restriction. -/
theorem hasDegree_map {U V : Cᵒᵖ} (f : U ⟶ V) {s : S.sheaf.obj.obj U} {n : ℤ}
    (hs : S.HasDegree U s n) : S.HasDegree V (S.sheaf.obj.map f s) n := by
  have h2 := NatTrans.naturality_apply
    (toSheafify J ((Functor.const Cᵒᵖ).obj (ULift.{w} ℤ))) f (ULift.up (α := ℤ) n)
  refine Eq.trans (NatTrans.naturality_apply S.degree.hom f s) ?_
  rw [hs]
  exact h2.symm

/-- The index set of the free graded module: pairs of an integer and a local section of that
degree. -/
abbrev Index (U : Cᵒᵖ) : Type w := Σ i : ℤ, {s : S.sheaf.obj.obj U // S.HasDegree U s i}

/-- Equality of indices is decidable, classically. -/
noncomputable instance (U : Cᵒᵖ) : DecidableEq (S.Index U) := Classical.decEq _

/-- The index attached to a local section of a given degree. -/
abbrev index {U : Cᵒᵖ} (s : S.sheaf.obj.obj U) {n : ℤ} (hs : S.HasDegree U s n) : S.Index U :=
  ⟨n, s, hs⟩

section Index

variable {S}

/-- Restriction of indices along a morphism of the site. -/
abbrev Index.map {U V : Cᵒᵖ} (f : U ⟶ V) (p : S.Index U) : S.Index V :=
  ⟨p.1, S.sheaf.obj.map f p.2.val, S.hasDegree_map f p.2.property⟩

/-- Two indices of the same degree agree as soon as their sections do. -/
theorem Index.mk_eq {U : Cᵒᵖ} {i : ℤ} {s s' : S.sheaf.obj.obj U} (hs : S.HasDegree U s i)
    (hs' : S.HasDegree U s' i) (h : s = s') : (⟨i, s, hs⟩ : S.Index U) = ⟨i, s', hs'⟩ := by
  subst h; rfl

/-- Restriction of indices along the identity is the identity. -/
theorem Index.map_id {U : Cᵒᵖ} (p : S.Index U) : Index.map (𝟙 U) p = p :=
  Index.mk_eq _ _ (Functor.map_id_apply _ _ _)

/-- Restriction of indices along a composite is the composite of the restrictions. -/
theorem Index.map_comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (p : S.Index U) :
    Index.map g (Index.map f p) = Index.map (f ≫ g) p :=
  Index.mk_eq _ _ (Functor.map_comp_apply _ _ _ _).symm

end Index

end SheafOfGradedSets

end Stacks

namespace SheafOfModules

open Stacks Stacks.SheafOfGradedSets

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Transport of a summand along an equality of indices. -/
theorem _root_.Stacks.SheafOfModules.DirectSum.of_heq {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {i j : ι} (h : i = j) (x : β i) (y : β j) (hxy : HEq x y) :
    _root_.DirectSum.of β i x = _root_.DirectSum.of β j y := by
  subst h
  rw [eq_of_heq hxy]

/-- Post-composition of a bilinear map of presheaves of modules with a morphism out of its
target. -/
def _root_.Stacks.SheafOfModules.postcompBilin {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {M : PresheafOfModules.{w₁} R₀}
    {N : PresheafOfModules.{w₂} R₀} {P Q : PresheafOfModules.{w₃} R₀}
    (β : Stacks.BilinearMap M N P) (g : P ⟶ Q) : Stacks.BilinearMap M N Q where
  app U := AddMonoidHom.mk' (fun x => ((g.app U).hom.toAddMonoidHom).comp (β.app U x))
    (fun x x' => by
      ext y
      change (g.app U) (β.app U (x + x') y) = (g.app U) (β.app U x y) + (g.app U) (β.app U x' y)
      rw [β.map_add_left, map_add])
  map_smul_left U r x y := by
    change (g.app U) (β.app U (r • x) y) = r • (g.app U) (β.app U x y)
    rw [β.map_smul_left, _root_.map_smul]
  map_smul_right U r x y := by
    change (g.app U) (β.app U x (r • y)) = r • (g.app U) (β.app U x y)
    rw [β.map_smul_right, _root_.map_smul]
  naturality {U V} f x y := by
    change Q.map f ((g.app U) (β.app U x y)) = (g.app V) (β.app V (M.map f x) (N.map f y))
    rw [← β.naturality f, ← PresheafOfModules.naturality_apply g f]

/-- The post-composite `postcompBilin β g` sends `(x, y)` to `g (β x y)`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.postcompBilin_app {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {M : PresheafOfModules.{w₁} R₀}
    {N : PresheafOfModules.{w₂} R₀} {P Q : PresheafOfModules.{w₃} R₀}
    (β : Stacks.BilinearMap M N P) (g : P ⟶ Q) (U : Cᵒᵖ) (x : M.obj U) (y : N.obj U) :
    (Stacks.SheafOfModules.postcompBilin β g).app U x y = g.app U (β.app U x y) := rfl

/-- Restriction commutes with transport along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.sectionRestrict_castHom (X : ℤ → SheafOfModules.{w₁} R) {k k' : ℤ} (h : k = k')
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : (X k).val.obj U) :
    sectionRestrict (X k').val f (Stacks.SheafOfModules.castHom X h U x) =
      Stacks.SheafOfModules.castHom X h V (sectionRestrict (X k).val f x) := by
  subst h; rfl

/-- Transporting the first argument of the multiplication of a graded algebra along an equality
of degrees. -/
theorem _root_.Stacks.SheafOfModules.GradedAlgebra.mul_castHom_left (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) {m m' j : ℤ} (h : m = m')
    (h' : m + j = m' + j) (U : Cᵒᵖ) (y : (A.piece m).val.obj U) (c : (A.piece j).val.obj U) :
    (A.mul m' j).app U (Stacks.SheafOfModules.castHom A.piece h U y) c =
      Stacks.SheafOfModules.castHom A.piece h' U ((A.mul m j).app U y c) := by
  subst h
  exact (eq_of_heq (Stacks.SheafOfModules.heq_castHom A.piece h' U _)).symm

/-- Transport along an equality of degrees commutes with a homomorphism of graded modules. -/
theorem _root_.Stacks.SheafOfModules.GradedModule.app_castHom {A' : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}
    {M N : Stacks.SheafOfModules.GradedModule.{t, a, w₁} A'} (φ : Stacks.SheafOfModules.GradedModule.Hom M N) {k k' : ℤ} (h : k = k')
    (U : Cᵒᵖ) (x : (M.piece k).val.obj U) :
    (φ.app k').val.app U (Stacks.SheafOfModules.castHom M.piece h U x) =
      Stacks.SheafOfModules.castHom N.piece h U ((φ.app k).val.app U x) := by
  subst h; rfl

/-- The action of a graded module commutes with restriction, with the target type of the
restriction maps written plainly. -/
theorem _root_.Stacks.SheafOfModules.GradedModule.smul_sectionRestrict {A' : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}
    (M : Stacks.SheafOfModules.GradedModule.{t, a, w₁} A') (n i : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (M.piece n).val.obj U) (y : (A'.piece i).val.obj U) :
    sectionRestrict (M.piece (n + i)).val f (M.smul n i U x y) =
      M.smul n i V (sectionRestrict (M.piece n).val f x)
        (sectionRestrict (A'.piece i).val f y) :=
  M.smul_naturality n i f x y

/-- A family of homogeneous local sections of a graded module indexed by a sheaf of graded
sets, compatible with restriction: a homogeneous section of degree `n` for every local section
of `S` of degree `n`. -/
structure _root_.Stacks.SheafOfModules.GradedGeneratorFamily [HasWeakSheafify J (Type w)] {A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}
    (S : SheafOfGradedSets.{w} J) (M : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) where
  /-- The homogeneous section attached to a local section of `S`. -/
  app (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (h : S.HasDegree U s n) : (M.piece n).val.obj U
  /-- The family is compatible with the restriction maps. -/
  naturality (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (s : S.sheaf.obj.obj U) (h : S.HasDegree U s n)
      (h' : S.HasDegree V (S.sheaf.obj.map f s) n) :
    (M.piece n).val.map f (app n U s h) = app n V (S.sheaf.obj.map f s) h'

/-- The naturality of a generator family, with the target type of the restriction maps written
plainly. -/
theorem _root_.Stacks.SheafOfModules.GradedGeneratorFamily.sectionRestrict_app [HasWeakSheafify J (Type w)]
    {A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R} {S : SheafOfGradedSets.{w} J}
    {M : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A} (g : Stacks.SheafOfModules.GradedGeneratorFamily S M) (n : ℤ)
    {U V : Cᵒᵖ} (f : U ⟶ V) (s : S.sheaf.obj.obj U) (h : S.HasDegree U s n)
    (h' : S.HasDegree V (S.sheaf.obj.map f s) n) :
    sectionRestrict (M.piece n).val f (g.app n U s h) =
      g.app n V (S.sheaf.obj.map f s) h' :=
  g.naturality n f s h h'

/-- **Push a family of homogeneous generators along a homomorphism of graded modules.** -/
def _root_.Stacks.SheafOfModules.GradedGeneratorFamily.map [HasWeakSheafify J (Type w)] {A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}
    {S : SheafOfGradedSets.{w} J} {M M' : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A}
    (g : Stacks.SheafOfModules.GradedGeneratorFamily S M) (φ : Stacks.SheafOfModules.GradedModule.Hom M M') :
    Stacks.SheafOfModules.GradedGeneratorFamily S M' where
  app n U s hs := (φ.app n).val.app U (g.app n U s hs)
  naturality n {U V} f s hs hs' :=
    (PresheafOfModules.naturality_apply (φ.app n).val f (g.app n U s hs)).symm.trans
      (congrArg (fun z => (φ.app n).val.app V z) (g.naturality n f s hs hs'))

/-- **Two families of homogeneous generators attaching the same section to every local section
are equal.** -/
theorem _root_.Stacks.SheafOfModules.GradedGeneratorFamily.ext [HasWeakSheafify J (Type w)] {A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}
    {S : SheafOfGradedSets.{w} J} {M : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A}
    {g g' : Stacks.SheafOfModules.GradedGeneratorFamily S M}
    (h : ∀ (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n),
      g.app n U s hs = g'.app n U s hs) : g = g' := by
  obtain ⟨a, ha⟩ := g
  obtain ⟨b, hb⟩ := g'
  obtain rfl : a = b := by
    funext n U s hs
    exact h n U s hs
  rfl

/-- The section a pushed family attaches to a local section. -/
@[simp] theorem _root_.Stacks.SheafOfModules.GradedGeneratorFamily.map_app [HasWeakSheafify J (Type w)]
    {A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R} {S : SheafOfGradedSets.{w} J}
    {M M' : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A} (g : Stacks.SheafOfModules.GradedGeneratorFamily S M)
    (φ : Stacks.SheafOfModules.GradedModule.Hom M M') (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) :
    (g.map φ).app n U s hs = (φ.app n).val.app U (g.app n U s hs) :=
  rfl

/-- The unit of `A`, transported to degree `j - j`, still acts as a left identity. -/
theorem _root_.Stacks.SheafOfModules.GradedAlgebra.mul_one_cast (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) (j m : ℤ) (U : Cᵒᵖ)
    (a : (A.piece m).val.obj U) :
    HEq ((A.mul (j - j) m).app U
        (Stacks.SheafOfModules.castHom A.piece (sub_self j).symm U (A.one.eval U)) a) a :=
  (heq_of_eq (A.mul_castHom_left (sub_self j).symm (by omega) U (A.one.eval U) a)).trans
    ((Stacks.SheafOfModules.heq_castHom A.piece (by omega) U _).trans (A.one_mul m U a))

/-- The extension to the sheafification of a morphism `φ` into a sheaf restricts to `φ` along the
unit of the sheafification. -/
private theorem _root_.Stacks.SheafOfModules.sheafifyHomEquiv'_symm_app_toSheafify [HasWeakSheafify J AddCommGrpCat.{w₁}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w₁}] {P : PresheafOfModules.{w₁} R.obj}
    {Z : SheafOfModules.{w₁} R} (φ : P ⟶ Z.val) (U : Cᵒᵖ) (ζ : P.obj U) :
    ((PresheafOfModules.sheafifyHomEquiv' (𝟙 R.obj) (CategoryTheory.toSheafify J P.presheaf)
      Z.isSheaf).symm φ).app U ((CategoryTheory.toSheafify J P.presheaf).app U ζ) = φ.app U ζ :=
  congrArg (fun ψ : P.presheaf ⟶ Z.val.presheaf => ψ.app U ζ)
    (PresheafOfModules.comp_toPresheaf_map_sheafifyHomEquiv'_symm_hom (𝟙 R.obj)
      (CategoryTheory.toSheafify J P.presheaf) Z.isSheaf φ)

section CoefficientPresentation

variable [HasWeakSheafify J (Type w)] (S : SheafOfGradedSets.{w} J)
  (X : ℤ → SheafOfModules.{a} R)

/-- The sections of the presentation of `X[S]` in degree `n`: the direct sum, over the
homogeneous local sections `s` of `S`, of the shifted pieces `X^{n - deg s}`. -/
abbrev _root_.Stacks.SheafOfModules.coeffSections (n : ℤ) (U : Cᵒᵖ) : Type max w a :=
  ⨁ p : S.Index U, ((X (n - p.1)).val.obj U : Type a)

/-- The summand of the presentation of `X[S]` indexed by a homogeneous local section `s` of
degree `i`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.coeffOf (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (x : (X (n - i)).val.obj U) : Stacks.SheafOfModules.coeffSections S X n U :=
  _root_.DirectSum.of _ ⟨i, s, hs⟩ x

/-- The summands of the presentation only depend on the data they display. -/
theorem _root_.Stacks.SheafOfModules.coeffOf_congr (n : ℤ) (U : Cᵒᵖ) (i : ℤ) {s s' : S.sheaf.obj.obj U}
    (hs : S.HasDegree U s i) (hs' : S.HasDegree U s' i)
    {x y : (X (n - i)).val.obj U} (h : s = s') (hxy : x = y) :
    Stacks.SheafOfModules.coeffOf S X n U i s hs x = Stacks.SheafOfModules.coeffOf S X n U i s' hs' y := by
  subst h; subst hxy; rfl

/-- The inclusion of a summand of the presentation of `X[S]` is additive. -/
theorem _root_.Stacks.SheafOfModules.coeffOf_add (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (x y : (X (n - i)).val.obj U) :
    Stacks.SheafOfModules.coeffOf S X n U i s hs (x + y) =
      Stacks.SheafOfModules.coeffOf S X n U i s hs x + Stacks.SheafOfModules.coeffOf S X n U i s hs y :=
  map_add (_root_.DirectSum.of (fun q : S.Index U => ((X (n - q.1)).val.obj U : Type a))
    ⟨i, s, hs⟩) x y

/-- The inclusion of a summand of the presentation of `X[S]` is `R`-linear. -/
theorem _root_.Stacks.SheafOfModules.coeffOf_smul (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (r : R.obj.obj U) (x : (X (n - i)).val.obj U) :
    Stacks.SheafOfModules.coeffOf S X n U i s hs (r • x) = r • Stacks.SheafOfModules.coeffOf S X n U i s hs x :=
  (_root_.DirectSum.lof (R.obj.obj U) (S.Index U)
    (fun q => ((X (n - q.1)).val.obj U : Type a)) ⟨i, s, hs⟩).map_smul r x

/-- The inclusion of a summand of the presentation of `X[S]` sends zero to zero. -/
theorem _root_.Stacks.SheafOfModules.coeffOf_zero (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) : Stacks.SheafOfModules.coeffOf S X n U i s hs 0 = 0 :=
  map_zero (_root_.DirectSum.of
    (fun q : S.Index U => ((X (n - q.1)).val.obj U : Type a)) ⟨i, s, hs⟩)

/-- The restriction map of the presentation, as an additive map. -/
noncomputable def _root_.Stacks.SheafOfModules.coeffRestrict (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    Stacks.SheafOfModules.coeffSections S X n U →+ Stacks.SheafOfModules.coeffSections S X n V :=
  _root_.DirectSum.toAddMonoid fun p =>
    (_root_.DirectSum.of (fun q : S.Index V => ((X (n - q.1)).val.obj V : Type a))
      (Index.map f p)).comp (sectionRestrict (X (n - p.1)).val f)

/-- Restriction sends the summand `s · x` of the presentation of `X[S]` to `s|_V · x|_V`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.coeffRestrict_coeffOf (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (i : ℤ)
    (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i) (x : (X (n - i)).val.obj U) :
    Stacks.SheafOfModules.coeffRestrict S X n f (Stacks.SheafOfModules.coeffOf S X n U i s hs x) =
      Stacks.SheafOfModules.coeffOf S X n V i (S.sheaf.obj.map f s) (S.hasDegree_map f hs)
        (sectionRestrict (X (n - i)).val f x) :=
  _root_.DirectSum.toAddMonoid_of _ _ _

/-- Two additive maps out of the presentation agree as soon as they agree on the summands. -/
theorem _root_.Stacks.SheafOfModules.coeffSections_addHom_ext {n : ℤ} {U : Cᵒᵖ} {G : Type*} [AddCommMonoid G]
    {φ ψ : Stacks.SheafOfModules.coeffSections S X n U →+ G}
    (h : ∀ (i : ℤ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i)
      (x : (X (n - i)).val.obj U),
      φ (Stacks.SheafOfModules.coeffOf S X n U i s hs x) = ψ (Stacks.SheafOfModules.coeffOf S X n U i s hs x)) : φ = ψ :=
  _root_.DirectSum.addHom_ext fun p x => by obtain ⟨i, s, hs⟩ := p; exact h i s hs x

/-- An induction principle for sections of the presentation. -/
theorem _root_.Stacks.SheafOfModules.coeffSections_induction {n : ℤ} {U : Cᵒᵖ} {P : Stacks.SheafOfModules.coeffSections S X n U → Prop}
    (hzero : P 0)
    (hof : ∀ (i : ℤ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i)
      (x : (X (n - i)).val.obj U), P (Stacks.SheafOfModules.coeffOf S X n U i s hs x))
    (hadd : ∀ m m', P m → P m' → P (m + m')) (m : Stacks.SheafOfModules.coeffSections S X n U) : P m := by
  induction m using _root_.DirectSum.induction_on with
  | zero => exact hzero
  | of p x => obtain ⟨i, s, hs⟩ := p; exact hof i s hs x
  | add m m' hm hm' => exact hadd m m' hm hm'

/-- The presentation of `X[S]` in degree `n`, as a presheaf of abelian groups. -/
noncomputable def _root_.Stacks.SheafOfModules.coeffAb (n : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{max w a} where
  obj U := AddCommGrpCat.of (Stacks.SheafOfModules.coeffSections S X n U)
  map {_ _} f := AddCommGrpCat.ofHom (Stacks.SheafOfModules.coeffRestrict S X n f)
  map_id U := by
    ext : 1
    refine Stacks.SheafOfModules.coeffSections_addHom_ext S X fun i s hs x => ?_
    change Stacks.SheafOfModules.coeffRestrict S X n (𝟙 U) (Stacks.SheafOfModules.coeffOf S X n U i s hs x) = Stacks.SheafOfModules.coeffOf S X n U i s hs x
    rw [Stacks.SheafOfModules.coeffRestrict_coeffOf]
    exact Stacks.SheafOfModules.coeffOf_congr S X n U i _ hs (Functor.map_id_apply S.sheaf.obj U s)
      (sectionRestrict_id _ _ x)
  map_comp {U V W} f g := by
    ext : 1
    refine Stacks.SheafOfModules.coeffSections_addHom_ext S X fun i s hs x => ?_
    change Stacks.SheafOfModules.coeffRestrict S X n (f ≫ g) (Stacks.SheafOfModules.coeffOf S X n U i s hs x) =
      Stacks.SheafOfModules.coeffRestrict S X n g (Stacks.SheafOfModules.coeffRestrict S X n f (Stacks.SheafOfModules.coeffOf S X n U i s hs x))
    rw [Stacks.SheafOfModules.coeffRestrict_coeffOf, Stacks.SheafOfModules.coeffRestrict_coeffOf, Stacks.SheafOfModules.coeffRestrict_coeffOf]
    exact Stacks.SheafOfModules.coeffOf_congr S X n W i _ _ (Functor.map_comp_apply S.sheaf.obj f g s)
      (sectionRestrict_comp _ f g x)

/-- The sections of `coeffAb S X n` are an `R`-module. -/
noncomputable instance _root_.Stacks.SheafOfModules.coeffAbModule (n : ℤ) (U : Cᵒᵖ) :
    Module (R.obj.obj U) ((Stacks.SheafOfModules.coeffAb S X n).obj U) :=
  inferInstanceAs (Module (R.obj.obj U) (Stacks.SheafOfModules.coeffSections S X n U))

/-- Restriction in the presentation of `X[S]` is semilinear along the restriction of `R`. -/
theorem _root_.Stacks.SheafOfModules.coeffRestrict_smul (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (r : R.obj.obj U)
    (m : Stacks.SheafOfModules.coeffSections S X n U) :
    Stacks.SheafOfModules.coeffRestrict S X n f (r • m) = R.obj.map f r • Stacks.SheafOfModules.coeffRestrict S X n f m := by
  induction m using Stacks.SheafOfModules.coeffSections_induction S X with
  | hzero => simp
  | hof i s hs x =>
    rw [← Stacks.SheafOfModules.coeffOf_smul, Stacks.SheafOfModules.coeffRestrict_coeffOf, Stacks.SheafOfModules.coeffRestrict_coeffOf, sectionRestrict_smul,
      Stacks.SheafOfModules.coeffOf_smul]
  | hadd m m' hm hm' => rw [smul_add, map_add, map_add, hm, hm', smul_add]

/-- The presentation of the degree-`n` piece of `X[S]`: the presheaf of modules whose sections
over `U` are `⨁_{s ∈ S(U)} s · X^{n - deg s}(U)`. -/
noncomputable def _root_.Stacks.SheafOfModules.coeffPres (n : ℤ) : PresheafOfModules.{max w a} R.obj :=
  PresheafOfModules.ofPresheaf (Stacks.SheafOfModules.coeffAb S X n) fun _ _ f r m => Stacks.SheafOfModules.coeffRestrict_smul S X n f r m

/-- The underlying presheaf of abelian groups of the presentation of `X[S]` is
`coeffAb S X n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.coeffPres_presheaf (n : ℤ) : (Stacks.SheafOfModules.coeffPres S X n).presheaf = Stacks.SheafOfModules.coeffAb S X n := rfl

/-- The sections of the presentation over an object of the site are, on the nose, the direct sum
of the shifted pieces of `X` indexed by the homogeneous local sections of `S`. -/
theorem _root_.Stacks.SheafOfModules.coeffPres_obj (n : ℤ) (U : Cᵒᵖ) :
    (Stacks.SheafOfModules.coeffPres S X n).obj U = ModuleCat.of (R.obj.obj U) (Stacks.SheafOfModules.coeffSections S X n U) := rfl

/-- Restriction in the presentation of `X[S]` sends the summand `s · x` to `s|_V · x|_V`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.coeffPres_sectionRestrict_coeffOf (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (i : ℤ)
    (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i) (x : (X (n - i)).val.obj U) :
    sectionRestrict (Stacks.SheafOfModules.coeffPres S X n) f (Stacks.SheafOfModules.coeffOf S X n U i s hs x) =
      Stacks.SheafOfModules.coeffOf S X n V i (S.sheaf.obj.map f s) (S.hasDegree_map f hs)
        (sectionRestrict (X (n - i)).val f x) :=
  Stacks.SheafOfModules.coeffRestrict_coeffOf S X n f i s hs x

end CoefficientPresentation

section Presentation

variable [HasWeakSheafify J (Type w)] (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) (S : SheafOfGradedSets.{w} J)

/-- The sections of the presentation of the free graded module in degree `n`: the direct sum,
over the homogeneous local sections `s` of `S`, of the shifted pieces `A^{n - deg s}`. -/
abbrev _root_.Stacks.SheafOfModules.freeSections (n : ℤ) (U : Cᵒᵖ) : Type max w a :=
  Stacks.SheafOfModules.coeffSections S A.piece n U

/-- The summand of the presentation of the free graded module indexed by a homogeneous local
section `s` of degree `i`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.freeOf (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (x : (A.piece (n - i)).val.obj U) : Stacks.SheafOfModules.freeSections A S n U :=
  Stacks.SheafOfModules.coeffOf S A.piece n U i s hs x

/-- The summands of the presentation only depend on the data they display. -/
theorem _root_.Stacks.SheafOfModules.freeOf_congr (n : ℤ) (U : Cᵒᵖ) (i : ℤ) {s s' : S.sheaf.obj.obj U}
    (hs : S.HasDegree U s i) (hs' : S.HasDegree U s' i)
    {x y : (A.piece (n - i)).val.obj U} (h : s = s') (hxy : x = y) :
    Stacks.SheafOfModules.freeOf A S n U i s hs x = Stacks.SheafOfModules.freeOf A S n U i s' hs' y :=
  Stacks.SheafOfModules.coeffOf_congr S A.piece n U i hs hs' h hxy

/-- The inclusion of a summand of the presentation is additive. -/
theorem _root_.Stacks.SheafOfModules.freeOf_add (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (x y : (A.piece (n - i)).val.obj U) :
    Stacks.SheafOfModules.freeOf A S n U i s hs (x + y) = Stacks.SheafOfModules.freeOf A S n U i s hs x + Stacks.SheafOfModules.freeOf A S n U i s hs y :=
  Stacks.SheafOfModules.coeffOf_add S A.piece n U i s hs x y

/-- The inclusion of a summand of the presentation is `R`-linear. -/
theorem _root_.Stacks.SheafOfModules.freeOf_smul (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (r : R.obj.obj U) (x : (A.piece (n - i)).val.obj U) :
    Stacks.SheafOfModules.freeOf A S n U i s hs (r • x) = r • Stacks.SheafOfModules.freeOf A S n U i s hs x :=
  Stacks.SheafOfModules.coeffOf_smul S A.piece n U i s hs r x

/-- The inclusion of a summand of the presentation sends zero to zero. -/
theorem _root_.Stacks.SheafOfModules.freeOf_zero (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) : Stacks.SheafOfModules.freeOf A S n U i s hs 0 = 0 :=
  Stacks.SheafOfModules.coeffOf_zero S A.piece n U i s hs

/-- The inclusion of a summand of the presentation commutes with integer multiples. -/
theorem _root_.Stacks.SheafOfModules.freeOf_zsmul (n : ℤ) (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (k : ℤ) (x : (A.piece (n - i)).val.obj U) :
    Stacks.SheafOfModules.freeOf A S n U i s hs (k • x) = k • Stacks.SheafOfModules.freeOf A S n U i s hs x :=
  AddMonoidHom.map_zsmul _ _ _

/-- The restriction map of the presentation, as an additive map. -/
noncomputable def _root_.Stacks.SheafOfModules.freeRestrict (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    Stacks.SheafOfModules.freeSections A S n U →+ Stacks.SheafOfModules.freeSections A S n V :=
  Stacks.SheafOfModules.coeffRestrict S A.piece n f

/-- Restriction sends the summand `s · x` to `s|_V · x|_V`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeRestrict_freeOf (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (i : ℤ)
    (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i) (x : (A.piece (n - i)).val.obj U) :
    Stacks.SheafOfModules.freeRestrict A S n f (Stacks.SheafOfModules.freeOf A S n U i s hs x) =
      Stacks.SheafOfModules.freeOf A S n V i (S.sheaf.obj.map f s) (S.hasDegree_map f hs)
        (sectionRestrict (A.piece (n - i)).val f x) :=
  Stacks.SheafOfModules.coeffRestrict_coeffOf S A.piece n f i s hs x

/-- Two additive maps out of the presentation agree as soon as they agree on the summands. -/
theorem _root_.Stacks.SheafOfModules.freeSections_addHom_ext {n : ℤ} {U : Cᵒᵖ} {G : Type*} [AddCommMonoid G]
    {φ ψ : Stacks.SheafOfModules.freeSections A S n U →+ G}
    (h : ∀ (i : ℤ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i)
      (x : (A.piece (n - i)).val.obj U),
      φ (Stacks.SheafOfModules.freeOf A S n U i s hs x) = ψ (Stacks.SheafOfModules.freeOf A S n U i s hs x)) : φ = ψ :=
  Stacks.SheafOfModules.coeffSections_addHom_ext S A.piece h

/-- An induction principle for sections of the presentation. -/
theorem _root_.Stacks.SheafOfModules.freeSections_induction {n : ℤ} {U : Cᵒᵖ} {P : Stacks.SheafOfModules.freeSections A S n U → Prop}
    (hzero : P 0)
    (hof : ∀ (i : ℤ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i)
      (x : (A.piece (n - i)).val.obj U), P (Stacks.SheafOfModules.freeOf A S n U i s hs x))
    (hadd : ∀ m m', P m → P m' → P (m + m')) (m : Stacks.SheafOfModules.freeSections A S n U) : P m :=
  Stacks.SheafOfModules.coeffSections_induction S A.piece hzero hof hadd m

/-- The presentation of the free graded module, as a presheaf of abelian groups. -/
noncomputable def _root_.Stacks.SheafOfModules.freeAb (n : ℤ) : Cᵒᵖ ⥤ AddCommGrpCat.{max w a} :=
  Stacks.SheafOfModules.coeffAb S A.piece n

/-- The sections of `freeAb A S n` are an `R`-module. -/
noncomputable instance _root_.Stacks.SheafOfModules.freeAbModule (n : ℤ) (U : Cᵒᵖ) :
    Module (R.obj.obj U) ((Stacks.SheafOfModules.freeAb A S n).obj U) :=
  Stacks.SheafOfModules.coeffAbModule S A.piece n U

/-- Restriction in the presentation is semilinear along the restriction of `R`. -/
theorem _root_.Stacks.SheafOfModules.freeRestrict_smul (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (r : R.obj.obj U)
    (m : Stacks.SheafOfModules.freeSections A S n U) :
    Stacks.SheafOfModules.freeRestrict A S n f (r • m) = R.obj.map f r • Stacks.SheafOfModules.freeRestrict A S n f m :=
  Stacks.SheafOfModules.coeffRestrict_smul S A.piece n f r m

/-- The presentation of the degree-`n` part of the free graded module: the presheaf of modules
whose sections over `U` are `⨁_{s ∈ S(U)} s · A^{n - deg s}(U)`. -/
noncomputable def _root_.Stacks.SheafOfModules.freePres (n : ℤ) : PresheafOfModules.{max w a} R.obj :=
  Stacks.SheafOfModules.coeffPres S A.piece n

/-- The underlying presheaf of abelian groups of the presentation is `freeAb A S n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freePres_presheaf (n : ℤ) : (Stacks.SheafOfModules.freePres A S n).presheaf = Stacks.SheafOfModules.freeAb A S n :=
  Stacks.SheafOfModules.coeffPres_presheaf S A.piece n

/-- The sections of the presentation over an object of the site are, on the nose, the direct
sum of the shifted pieces of `A` indexed by the homogeneous local sections of `S`. -/
theorem _root_.Stacks.SheafOfModules.freePres_obj (n : ℤ) (U : Cᵒᵖ) :
    (Stacks.SheafOfModules.freePres A S n).obj U = ModuleCat.of (R.obj.obj U) (Stacks.SheafOfModules.freeSections A S n U) :=
  Stacks.SheafOfModules.coeffPres_obj S A.piece n U

/-- Restriction in the presentation sends the summand `s · x` to `s|_V · x|_V`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freePres_sectionRestrict_freeOf (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (i : ℤ)
    (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s i) (x : (A.piece (n - i)).val.obj U) :
    sectionRestrict (Stacks.SheafOfModules.freePres A S n) f (Stacks.SheafOfModules.freeOf A S n U i s hs x) =
      Stacks.SheafOfModules.freeOf A S n V i (S.sheaf.obj.map f s) (S.hasDegree_map f hs)
        (sectionRestrict (A.piece (n - i)).val f x) :=
  Stacks.SheafOfModules.coeffPres_sectionRestrict_coeffOf S A.piece n f i s hs x

/-- The degree bookkeeping of the action: a generator of degree `j` contributes `A^{n - j}` in
total degree `n`, and multiplying by a section of `A^i` lands in total degree `n + i`. -/
theorem _root_.Stacks.SheafOfModules.freeDeg (n i j : ℤ) : n - j + i = n + i - j := by omega

/-- The degree of a generator plus the degree of its coefficient is the total degree. -/
theorem _root_.Stacks.SheafOfModules.freeDegAdd (n j : ℤ) : j + (n - j) = n := by omega

/-- The action of a homogeneous section of `A` on one summand of the presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.presActComp (n i : ℤ) (U : Cᵒᵖ) (p : S.Index U) :
    ((A.piece (n - p.1)).val.obj U : Type a) →+
      ((A.piece i).val.obj U →+ Stacks.SheafOfModules.freeSections A S (n + i) U) :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun b => Stacks.SheafOfModules.freeOf A S (n + i) U p.1 p.2.val p.2.property
        (Stacks.SheafOfModules.castHom A.piece (Stacks.SheafOfModules.freeDeg n i p.1) U ((A.mul (n - p.1) i).app U x b)))
      (fun b b' => by rw [map_add, map_add, Stacks.SheafOfModules.freeOf_add]))
    (fun x x' => by
      ext b : 1
      change Stacks.SheafOfModules.freeOf A S (n + i) U p.1 p.2.val p.2.property
          (Stacks.SheafOfModules.castHom A.piece (Stacks.SheafOfModules.freeDeg n i p.1) U ((A.mul (n - p.1) i).app U (x + x') b)) = _
      rw [(A.mul (n - p.1) i).map_add_left, map_add, Stacks.SheafOfModules.freeOf_add]
      rfl)

/-- The action of homogeneous sections of `A` on the presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.presAct (n i : ℤ) (U : Cᵒᵖ) :
    Stacks.SheafOfModules.freeSections A S n U →+ ((A.piece i).val.obj U →+ Stacks.SheafOfModules.freeSections A S (n + i) U) :=
  _root_.DirectSum.toAddMonoid fun p => Stacks.SheafOfModules.presActComp A S n i U p

/-- A section `b` of `A` acts on the summand `s · x` of the presentation as `s · (x b)`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.presAct_freeOf (n i : ℤ) (U : Cᵒᵖ) (j : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s j) (x : (A.piece (n - j)).val.obj U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.presAct A S n i U (Stacks.SheafOfModules.freeOf A S n U j s hs x) b =
      Stacks.SheafOfModules.freeOf A S (n + i) U j s hs
        (Stacks.SheafOfModules.castHom A.piece (Stacks.SheafOfModules.freeDeg n i j) U ((A.mul (n - j) i).app U x b)) := by
  change (_root_.DirectSum.toAddMonoid (fun p => Stacks.SheafOfModules.presActComp A S n i U p)
    (Stacks.SheafOfModules.freeOf A S n U j s hs x)) b = _
  rw [_root_.DirectSum.toAddMonoid_of]
  rfl

/-- The action of `A` on the presentation is `R`-linear in the section of the presentation. -/
theorem _root_.Stacks.SheafOfModules.presAct_smul_left (n i : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (ξ : Stacks.SheafOfModules.freeSections A S n U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.presAct A S n i U (r • ξ) b = r • Stacks.SheafOfModules.presAct A S n i U ξ b := by
  induction ξ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [← Stacks.SheafOfModules.freeOf_smul, Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.presAct_freeOf, (A.mul (n - j) i).map_smul_left,
      Stacks.SheafOfModules.castHom_smul, Stacks.SheafOfModules.freeOf_smul]
  | hadd ξ ξ' hξ hξ' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hξ, hξ']

/-- The action of `A` on the presentation is `R`-linear in the section of `A`. -/
theorem _root_.Stacks.SheafOfModules.presAct_smul_right (n i : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (ξ : Stacks.SheafOfModules.freeSections A S n U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.presAct A S n i U ξ (r • b) = r • Stacks.SheafOfModules.presAct A S n i U ξ b := by
  induction ξ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.presAct_freeOf, (A.mul (n - j) i).map_smul_right, Stacks.SheafOfModules.castHom_smul,
      Stacks.SheafOfModules.freeOf_smul]
  | hadd ξ ξ' hξ hξ' => simp only [map_add, AddMonoidHom.add_apply, hξ, hξ', smul_add]

/-- The action on the presentation commutes with multiplication by an integer in the module
variable. -/
theorem _root_.Stacks.SheafOfModules.presAct_zsmul_left (n i : ℤ) (U : Cᵒᵖ) (k : ℤ) (ζ : Stacks.SheafOfModules.freeSections A S n U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.presAct A S n i U (k • ζ) b = k • Stacks.SheafOfModules.presAct A S n i U ζ b := by
  rw [AddMonoidHom.map_zsmul]; rfl

/-- The action of `A` on the presentation commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.presAct_naturality (n i : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (ξ : Stacks.SheafOfModules.freeSections A S n U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.freeRestrict A S (n + i) f (Stacks.SheafOfModules.presAct A S n i U ξ b) =
      Stacks.SheafOfModules.presAct A S n i V (Stacks.SheafOfModules.freeRestrict A S n f ξ) (sectionRestrict (A.piece i).val f b) := by
  induction ξ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.freeRestrict_freeOf, Stacks.SheafOfModules.freeRestrict_freeOf, Stacks.SheafOfModules.presAct_freeOf,
      Stacks.SheafOfModules.sectionRestrict_castHom]
    exact Stacks.SheafOfModules.freeOf_congr A S (n + i) V j _ _ rfl
      (congrArg (Stacks.SheafOfModules.castHom A.piece (Stacks.SheafOfModules.freeDeg n i j) V) ((A.mul (n - j) i).naturality f x b))
  | hadd ξ ξ' hξ hξ' => simp only [map_add, AddMonoidHom.add_apply, hξ, hξ']

/-- The action of homogeneous sections of `A` on the presentation, as a bilinear map. -/
noncomputable def _root_.Stacks.SheafOfModules.presActBilin (n i : ℤ) :
    Stacks.BilinearMap (Stacks.SheafOfModules.freePres A S n) (A.piece i).val (Stacks.SheafOfModules.freePres A S (n + i)) where
  app U := Stacks.SheafOfModules.presAct A S n i U
  map_smul_left U r x y := Stacks.SheafOfModules.presAct_smul_left A S n i U r x y
  map_smul_right U r x y := Stacks.SheafOfModules.presAct_smul_right A S n i U r x y
  naturality {_ _} f x y := Stacks.SheafOfModules.presAct_naturality A S n i f x y

/-- Transport of sections of the presentation along an equality of degrees. -/
noncomputable def _root_.Stacks.SheafOfModules.freeCast {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) :
    Stacks.SheafOfModules.freeSections A S k U →+ Stacks.SheafOfModules.freeSections A S k' U := by
  subst h; exact AddMonoidHom.id _

/-- Transport along the reflexive equality of degrees is the identity. -/
theorem _root_.Stacks.SheafOfModules.freeCast_rfl {k : ℤ} (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S k U) :
    Stacks.SheafOfModules.freeCast A S (rfl : k = k) U ζ = ζ := rfl

/-- A section of the presentation is heterogeneously equal to its transport. -/
theorem _root_.Stacks.SheafOfModules.heq_freeCast {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S k U) :
    HEq (Stacks.SheafOfModules.freeCast A S h U ζ) ζ := by subst h; rfl

/-- Heterogeneously equal sections of the presentation have equal transports to a common
degree. -/
theorem _root_.Stacks.SheafOfModules.freeCast_eq_freeCast {k k' l : ℤ} (h : k = l) (h' : k' = l) (U : Cᵒᵖ)
    {ζ : Stacks.SheafOfModules.freeSections A S k U} {ζ' : Stacks.SheafOfModules.freeSections A S k' U} (hζ : HEq ζ ζ') :
    Stacks.SheafOfModules.freeCast A S h U ζ = Stacks.SheafOfModules.freeCast A S h' U ζ' :=
  eq_of_heq ((Stacks.SheafOfModules.heq_freeCast A S h U ζ).trans (hζ.trans (Stacks.SheafOfModules.heq_freeCast A S h' U ζ').symm))

/-- A section of the presentation is heterogeneously equal to any section equal to its
transport. -/
theorem _root_.Stacks.SheafOfModules.heq_of_freeCast_eq {k k' : ℤ} (h : k = k') (U : Cᵒᵖ)
    {ζ : Stacks.SheafOfModules.freeSections A S k U} {ζ' : Stacks.SheafOfModules.freeSections A S k' U} (hζ : Stacks.SheafOfModules.freeCast A S h U ζ = ζ') :
    HEq ζ ζ' :=
  (Stacks.SheafOfModules.heq_freeCast A S h U ζ).symm.trans (heq_of_eq hζ)

/-- Transport of the summand `s · x` along an equality of degrees is the summand `s · x'`, where
`x'` is the transport of the coefficient `x`. -/
theorem _root_.Stacks.SheafOfModules.freeCast_freeOf {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (i : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s i) (x : (A.piece (k - i)).val.obj U) (h' : k - i = k' - i) :
    Stacks.SheafOfModules.freeCast A S h U (Stacks.SheafOfModules.freeOf A S k U i s hs x) =
      Stacks.SheafOfModules.freeOf A S k' U i s hs (Stacks.SheafOfModules.castHom A.piece h' U x) := by
  subst h
  exact Stacks.SheafOfModules.freeOf_congr A S k U i hs hs rfl (eq_of_heq (Stacks.SheafOfModules.heq_castHom A.piece h' U x)).symm

/-- Transport of sections of the presentation commutes with multiplication by an integer. -/
theorem _root_.Stacks.SheafOfModules.freeCast_zsmul {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (m : ℤ) (ζ : Stacks.SheafOfModules.freeSections A S k U) :
    Stacks.SheafOfModules.freeCast A S h U (m • ζ) = m • Stacks.SheafOfModules.freeCast A S h U ζ :=
  AddMonoidHom.map_zsmul _ _ _

/-- The unit of `A` acts as the identity on the presentation. -/
theorem _root_.Stacks.SheafOfModules.presAct_one (n : ℤ) (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S n).obj U) :
    Stacks.SheafOfModules.freeCast A S (add_zero n) U (Stacks.SheafOfModules.presAct A S n 0 U ζ (A.one.eval U)) = ζ := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.freeCast_freeOf A S (add_zero n) U j s hs _ (by omega),
      Stacks.SheafOfModules.Cofree.castHom_castHom]
    exact Stacks.SheafOfModules.freeOf_congr A S n U j hs hs rfl
      (eq_of_heq ((Stacks.SheafOfModules.heq_castHom A.piece _ U _).trans (A.mul_one (n - j) U x)))
  | hadd ζ ζ' hζ hζ' => simp only [map_add, AddMonoidHom.add_apply, hζ, hζ']

/-- The action on the presentation is associative. -/
theorem _root_.Stacks.SheafOfModules.presAct_assoc (n i j : ℤ) (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S n).obj U)
    (b : (A.piece i).val.obj U) (c : (A.piece j).val.obj U) :
    Stacks.SheafOfModules.freeCast A S (add_assoc n i j) U (Stacks.SheafOfModules.presAct A S (n + i) j U (Stacks.SheafOfModules.presAct A S n i U ζ b) c) =
      Stacks.SheafOfModules.presAct A S n (i + j) U ζ ((A.mul i j).app U b c) := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof k s hs x =>
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.presAct_freeOf,
      Stacks.SheafOfModules.freeCast_freeOf A S (add_assoc n i j) U k s hs _ (by omega), Stacks.SheafOfModules.presAct_freeOf,
      Stacks.SheafOfModules.Cofree.castHom_castHom, A.mul_castHom_left (Stacks.SheafOfModules.freeDeg n i k) (by omega), Stacks.SheafOfModules.Cofree.castHom_castHom]
    refine Stacks.SheafOfModules.freeOf_congr A S (n + (i + j)) U k hs hs rfl ?_
    exact Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (A.mul_assoc (n - k) i j U x b c)
  | hadd ζ ζ' hζ hζ' => simp only [map_add, AddMonoidHom.add_apply, hζ, hζ']

section Lift

variable (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) (g : Stacks.SheafOfModules.GradedGeneratorFamily S N)

/-- The map from the presentation to a graded module determined by a family of generators. -/
noncomputable def _root_.Stacks.SheafOfModules.liftAdd (n : ℤ) (U : Cᵒᵖ) :
    Stacks.SheafOfModules.freeSections A S n U →+ ((N.piece n).val.obj U : Type max w a) :=
  _root_.DirectSum.toAddMonoid fun p =>
    AddMonoidHom.mk'
      (fun x => Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n p.1) U
        (N.smul p.1 (n - p.1) U (g.app p.1 U p.2.val p.2.property) x))
      (fun x y => by rw [map_add, map_add])

/-- The lift of a generator family `g` sends the summand `s · x` to `g s` acted on by `x`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.liftAdd_freeOf (n : ℤ) (U : Cᵒᵖ) (j : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s j) (x : (A.piece (n - j)).val.obj U) :
    Stacks.SheafOfModules.liftAdd A S N g n U (Stacks.SheafOfModules.freeOf A S n U j s hs x) =
      Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n j) U (N.smul j (n - j) U (g.app j U s hs) x) :=
  _root_.DirectSum.toAddMonoid_of _ _ _

/-- The lift of a generator family to the presentation is `R`-linear. -/
theorem _root_.Stacks.SheafOfModules.liftAdd_smul (n : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    Stacks.SheafOfModules.liftAdd A S N g n U (r • ζ) = r • Stacks.SheafOfModules.liftAdd A S N g n U ζ := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [← Stacks.SheafOfModules.freeOf_smul, Stacks.SheafOfModules.liftAdd_freeOf, Stacks.SheafOfModules.liftAdd_freeOf, N.smul_smul_right, Stacks.SheafOfModules.castHom_smul]
  | hadd ζ ζ' hζ hζ' => rw [smul_add, map_add, map_add, hζ, hζ', smul_add]

/-- The lift of a generator family to the presentation commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.liftAdd_naturality (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    Stacks.SheafOfModules.liftAdd A S N g n V (Stacks.SheafOfModules.freeRestrict A S n f ζ) =
      sectionRestrict (N.piece n).val f (Stacks.SheafOfModules.liftAdd A S N g n U ζ) := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.freeRestrict_freeOf, Stacks.SheafOfModules.liftAdd_freeOf, Stacks.SheafOfModules.liftAdd_freeOf, Stacks.SheafOfModules.sectionRestrict_castHom,
      N.smul_sectionRestrict, g.sectionRestrict_app j f s hs (S.hasDegree_map f hs)]
  | hadd ζ ζ' hζ hζ' => simp only [map_add, hζ, hζ']

/-- The morphism of presheaves of modules from the presentation to a graded module determined
by a family of generators. -/
noncomputable def _root_.Stacks.SheafOfModules.liftPres (n : ℤ) : Stacks.SheafOfModules.freePres A S n ⟶ (N.piece n).val where
  app U := ModuleCat.ofHom
    { toFun := fun ζ => Stacks.SheafOfModules.liftAdd A S N g n U ζ
      map_add' := fun ζ ζ' => map_add (Stacks.SheafOfModules.liftAdd A S N g n U) ζ ζ'
      map_smul' := fun r ζ => Stacks.SheafOfModules.liftAdd_smul A S N g n U r ζ }
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun ζ => Stacks.SheafOfModules.liftAdd_naturality A S N g n f ζ)

/-- The components of `liftPres` are `liftAdd`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.liftPres_app (n : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    (Stacks.SheafOfModules.liftPres A S N g n).app U ζ = Stacks.SheafOfModules.liftAdd A S N g n U ζ := rfl

/-- The lift is compatible with the action of `A`, at the level of the presentation. -/
theorem _root_.Stacks.SheafOfModules.liftAdd_presAct (n i : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S n U)
    (b : (A.piece i).val.obj U) :
    Stacks.SheafOfModules.liftAdd A S N g (n + i) U (Stacks.SheafOfModules.presAct A S n i U ζ b) =
      N.smul n i U (Stacks.SheafOfModules.liftAdd A S N g n U ζ) b := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction A S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.liftAdd_freeOf, Stacks.SheafOfModules.liftAdd_freeOf,
      Stacks.SheafOfModules.Cofree.smul_castHom_right N (Stacks.SheafOfModules.freeDeg n i j), Stacks.SheafOfModules.Cofree.smul_castHom_left N (Stacks.SheafOfModules.freeDegAdd n j),
      Stacks.SheafOfModules.Cofree.castHom_castHom]
    exact Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (N.smul_mul j (n - j) i U (g.app j U s hs) x b).symm
  | hadd ζ ζ' hζ hζ' => simp only [map_add, AddMonoidHom.add_apply, hζ, hζ']

end Lift

end Presentation

/-- The degree bookkeeping of the differential. -/
theorem _root_.Stacks.SheafOfModules.dDeg (n j : ℤ) : n - j + 1 = n + 1 - j := by omega

/-- The differential of `A` commutes with transport along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.algD_castHom (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) {k k' : ℤ} (h : k = k')
    (h' : k + 1 = k' + 1) (U : Cᵒᵖ) (z : (D.complex.X k).val.obj U) :
    Root.SheafOfModules.homSections (D.complex.d k' (k' + 1)) U (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece h U z) =
      Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece h' U (Root.SheafOfModules.homSections (D.complex.d k (k + 1)) U z) := by
  subst h
  exact (eq_of_heq (Stacks.SheafOfModules.heq_castHom D.toGradedAlgebra.piece h' U _)).symm

/-- The signed Leibniz rule of a sheaf of differential graded algebras, with its two transports
written through `SheafOfModules.castHom` and its degree family spelled as the pieces of the
underlying sheaf of graded algebras. This is the form the free module consumes. -/
theorem _root_.Stacks.SheafOfModules.algD_mul (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) (n i : ℤ) (U : Cᵒᵖ)
    (x : (D.toGradedAlgebra.piece n).val.obj U) (y : (D.toGradedAlgebra.piece i).val.obj U) :
    Root.SheafOfModules.homSections (D.complex.d (n + i) (n + i + 1)) U ((D.toGradedAlgebra.mul n i).app U x y) =
      Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (add_right_comm n 1 i) U
          ((D.toGradedAlgebra.mul (n + 1) i).app U (Root.SheafOfModules.homSections (D.complex.d n (n + 1)) U x) y)
        + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (add_assoc n i 1).symm U
            ((D.toGradedAlgebra.mul n (i + 1)).app U x
              (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U y)) := by
  simp only [Stacks.SheafOfModules.castHom_apply]
  exact D.leibniz n i U x y

section Differential

variable [HasWeakSheafify J (Type w)] (S : SheafOfGradedSets.{w} J)
  (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)

/-- The differential of the presentation of `A[S]`: the generators are closed, so the Leibniz
rule forces `d (s · a) = (-1)^{deg s} s · d a`. -/
noncomputable def _root_.Stacks.SheafOfModules.dPres (n : ℤ) (U : Cᵒᵖ) :
    Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U →+ Stacks.SheafOfModules.freeSections D.toGradedAlgebra S (n + 1) U :=
  _root_.DirectSum.toAddMonoid fun p =>
    AddMonoidHom.mk'
      (fun x => (Int.negOnePow p.1 : ℤ) •
          Stacks.SheafOfModules.freeOf D.toGradedAlgebra S (n + 1) U p.1 p.2.val p.2.property
        (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (Stacks.SheafOfModules.dDeg n p.1) U
          (Root.SheafOfModules.homSections (D.complex.d (n - p.1) (n - p.1 + 1)) U x)))
      (fun x y => by rw [map_add, map_add, Stacks.SheafOfModules.freeOf_add, smul_add])

/-- The differential of the presentation on a summand: `d (s · x) = (-1)^{deg s} s · d x`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.dPres_freeOf (n : ℤ) (U : Cᵒᵖ) (j : ℤ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s j) (x : (D.complex.X (n - j)).val.obj U) :
    Stacks.SheafOfModules.dPres S D n U (Stacks.SheafOfModules.freeOf D.toGradedAlgebra S n U j s hs x) =
      (Int.negOnePow j : ℤ) • Stacks.SheafOfModules.freeOf D.toGradedAlgebra S (n + 1) U j s hs
        (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (Stacks.SheafOfModules.dDeg n j) U
          (Root.SheafOfModules.homSections (D.complex.d (n - j) (n - j + 1)) U x)) :=
  _root_.DirectSum.toAddMonoid_of _ _ _

/-- The differential of the presentation is `R`-linear. -/
theorem _root_.Stacks.SheafOfModules.dPres_smul (n : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U)
    (ζ : Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U) :
    Stacks.SheafOfModules.dPres S D n U (r • ζ) = r • Stacks.SheafOfModules.dPres S D n U ζ := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction D.toGradedAlgebra S with
  | hzero => simp
  | hof j s hs x =>
    rw [← Stacks.SheafOfModules.freeOf_smul, Stacks.SheafOfModules.dPres_freeOf, Stacks.SheafOfModules.dPres_freeOf, Stacks.SheafOfModules.homSections_smul, Stacks.SheafOfModules.castHom_smul, Stacks.SheafOfModules.freeOf_smul,
      smul_comm]
  | hadd ζ ζ' hζ hζ' => rw [smul_add, map_add, map_add, hζ, hζ', smul_add]

/-- The differential of the presentation commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.dPres_naturality (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V)
    (ζ : Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U) :
    Stacks.SheafOfModules.dPres S D n V (Stacks.SheafOfModules.freeRestrict D.toGradedAlgebra S n f ζ) =
      Stacks.SheafOfModules.freeRestrict D.toGradedAlgebra S (n + 1) f (Stacks.SheafOfModules.dPres S D n U ζ) := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction D.toGradedAlgebra S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.freeRestrict_freeOf, Stacks.SheafOfModules.dPres_freeOf, Stacks.SheafOfModules.dPres_freeOf, AddMonoidHom.map_zsmul,
      Stacks.SheafOfModules.freeRestrict_freeOf, Stacks.SheafOfModules.sectionRestrict_castHom]
    refine congrArg (fun z => (Int.negOnePow j : ℤ) • z) ?_
    refine Stacks.SheafOfModules.freeOf_congr D.toGradedAlgebra S (n + 1) V j _ _ rfl ?_
    exact congrArg (fun z => Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (Stacks.SheafOfModules.dDeg n j) V z)
      (Stacks.SheafOfModules.homSections_naturality (D.complex.d (n - j) (n - j + 1)) f x).symm
  | hadd ζ ζ' hζ hζ' => simp only [map_add, hζ, hζ']

/-- The differential of the presentation squares to zero. -/
theorem _root_.Stacks.SheafOfModules.dPres_dPres (n : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U) :
    Stacks.SheafOfModules.dPres S D (n + 1) U (Stacks.SheafOfModules.dPres S D n U ζ) = 0 := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction D.toGradedAlgebra S with
  | hzero => simp
  | hof j s hs x =>
    rw [Stacks.SheafOfModules.dPres_freeOf, AddMonoidHom.map_zsmul, Stacks.SheafOfModules.dPres_freeOf,
      Stacks.SheafOfModules.algD_castHom D (Stacks.SheafOfModules.dDeg n j) (by omega) U, Stacks.SheafOfModules.Cofree.algD_algD (A := D) (n - j) U x]
    simp
  | hadd ζ ζ' hζ hζ' => rw [map_add, map_add, hζ, hζ', add_zero]

/-- **The Leibniz rule on the presentation.** The generators are closed, so the signed Leibniz
rule of the algebra propagates to the presentation of the free module: the differential of
`ζ · b` is `(d ζ) · b` corrected by `(-1)^n ζ · (d b)`, in the degrees that forces. -/
theorem _root_.Stacks.SheafOfModules.dPres_presAct (n i : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U)
    (b : (D.toGradedAlgebra.piece i).val.obj U) :
    Stacks.SheafOfModules.dPres S D (n + i) U (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n i U ζ b) =
      Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_right_comm n 1 i) U
          (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i U (Stacks.SheafOfModules.dPres S D n U ζ) b)
        + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_assoc n i 1).symm U
            (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n (i + 1) U ζ
              (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b)) := by
  induction ζ using Stacks.SheafOfModules.freeSections_induction D.toGradedAlgebra S with
  | hzero => simp only [map_zero, AddMonoidHom.zero_apply, smul_zero, add_zero]
  | hof j s hs x =>
    have hsign : (Int.negOnePow j : ℤ) * (Int.negOnePow (n - j) : ℤ) = (Int.negOnePow n : ℤ) := by
      rw [← Units.val_mul, ← Int.negOnePow_add, Stacks.SheafOfModules.freeDegAdd n j]
    rw [Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.dPres_freeOf, Stacks.SheafOfModules.dPres_freeOf, Stacks.SheafOfModules.presAct_zsmul_left, Stacks.SheafOfModules.presAct_freeOf,
      Stacks.SheafOfModules.GradedAlgebra.mul_castHom_left D.toGradedAlgebra (Stacks.SheafOfModules.dDeg n j) (by omega) U,
      Stacks.SheafOfModules.algD_castHom D (Stacks.SheafOfModules.freeDeg n i j) (by omega) U, Stacks.SheafOfModules.presAct_freeOf, Stacks.SheafOfModules.freeCast_zsmul,
      Stacks.SheafOfModules.freeCast_freeOf D.toGradedAlgebra S (add_right_comm n 1 i) U j s hs _ (by omega),
      Stacks.SheafOfModules.freeCast_freeOf D.toGradedAlgebra S (add_assoc n i 1).symm U j s hs _ (by omega),
      Stacks.SheafOfModules.algD_mul D (n - j) i U x b]
    simp only [map_add, map_zsmul, Stacks.SheafOfModules.Cofree.castHom_castHom]
    rw [smul_add, smul_smul, hsign]
  | hadd ζ ζ' hζ hζ' =>
    simp only [map_add, AddMonoidHom.add_apply, hζ, hζ', smul_add]
    abel

/-- The differential of the presentation, as a morphism of presheaves of modules. -/
noncomputable def _root_.Stacks.SheafOfModules.dPresHom (n : ℤ) :
    Stacks.SheafOfModules.freePres D.toGradedAlgebra S n ⟶ Stacks.SheafOfModules.freePres D.toGradedAlgebra S (n + 1) where
  app U := ModuleCat.ofHom
    { toFun := fun ζ => Stacks.SheafOfModules.dPres S D n U ζ
      map_add' := fun ζ ζ' => map_add (Stacks.SheafOfModules.dPres S D n U) ζ ζ'
      map_smul' := fun r ζ => Stacks.SheafOfModules.dPres_smul S D n U r ζ }
  naturality f := ModuleCat.hom_ext (LinearMap.ext fun ζ => Stacks.SheafOfModules.dPres_naturality S D n f ζ)

/-- The components of `dPresHom` are `dPres`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.dPresHom_app (n : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections D.toGradedAlgebra S n U) :
    (Stacks.SheafOfModules.dPresHom S D n).app U ζ = Stacks.SheafOfModules.dPres S D n U ζ := rfl

end Differential

section CoefficientSheafify

variable [HasWeakSheafify J (Type w)] [HasWeakSheafify J AddCommGrpCat.{max w a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}] (S : SheafOfGradedSets.{w} J)

/-- The degree-`n` piece of `X[S]`: the sheafification of the presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.coeffPiece (X : ℤ → SheafOfModules.{a} R) (n : ℤ) :
    SheafOfModules.{max w a} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj (Stacks.SheafOfModules.coeffPres S X n)

/-- The canonical morphism from the presentation to the degree-`n` piece of `X[S]`. -/
noncomputable def _root_.Stacks.SheafOfModules.coeffUnit (X : ℤ → SheafOfModules.{a} R) (n : ℤ) :
    Stacks.SheafOfModules.coeffPres S X n ⟶ (Stacks.SheafOfModules.coeffPiece S X n).val :=
  PresheafOfModules.toSheafify (𝟙 R.obj)
    (CategoryTheory.toSheafify J (Stacks.SheafOfModules.coeffPres S X n).presheaf)

/-- The morphism from the presentation of `X[S]` to its sheafification is locally
surjective. -/
instance _root_.Stacks.SheafOfModules.instIsLocallySurjectiveCoeffUnit (X : ℤ → SheafOfModules.{a} R) (n : ℤ) :
    PresheafOfModules.IsLocallySurjective J (Stacks.SheafOfModules.coeffUnit S X n) :=
  inferInstanceAs (PresheafOfModules.IsLocallySurjective J
    (PresheafOfModules.toSheafify (𝟙 R.obj) _))

/-- The morphism from the presentation of `X[S]` to its sheafification is locally
injective. -/
instance _root_.Stacks.SheafOfModules.instIsLocallyInjectiveCoeffUnit (X : ℤ → SheafOfModules.{a} R) (n : ℤ) :
    PresheafOfModules.IsLocallyInjective J (Stacks.SheafOfModules.coeffUnit S X n) :=
  inferInstanceAs (PresheafOfModules.IsLocallyInjective J
    (PresheafOfModules.toSheafify (𝟙 R.obj) _))

/-- **Two morphisms out of a piece of `X[S]` which agree on the image of the presentation are
equal.** -/
theorem _root_.Stacks.SheafOfModules.coeffPiece_hom_ext {X : ℤ → SheafOfModules.{a} R} {Z : SheafOfModules.{max w a} R}
    {n : ℤ} {φ ψ : Stacks.SheafOfModules.coeffPiece S X n ⟶ Z}
    (h : ∀ (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.coeffPres S X n).obj U),
      φ.val.app U ((Stacks.SheafOfModules.coeffUnit S X n).app U ζ) = ψ.val.app U ((Stacks.SheafOfModules.coeffUnit S X n).app U ζ)) :
    φ = ψ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine Stacks.eq_of_forall_lift Z.isSheaf.isSeparated (Stacks.SheafOfModules.coeffUnit S X n) x _ _ ?_
  intro Y f m hm
  change sectionRestrict Z.val f (φ.val.app U x) = sectionRestrict Z.val f (ψ.val.app U x)
  calc sectionRestrict Z.val f (φ.val.app U x)
      = φ.val.app Y (sectionRestrict (Stacks.SheafOfModules.coeffPiece S X n).val f x) :=
        (PresheafOfModules.naturality_apply φ.val f x).symm
    _ = φ.val.app Y ((Stacks.SheafOfModules.coeffUnit S X n).app Y m) := congrArg (fun z => φ.val.app Y z) hm.symm
    _ = ψ.val.app Y ((Stacks.SheafOfModules.coeffUnit S X n).app Y m) := h Y m
    _ = ψ.val.app Y (sectionRestrict (Stacks.SheafOfModules.coeffPiece S X n).val f x) :=
        congrArg (fun z => ψ.val.app Y z) hm
    _ = sectionRestrict Z.val f (ψ.val.app U x) :=
        PresheafOfModules.naturality_apply ψ.val f x

end CoefficientSheafify

section Sheafify

variable [HasWeakSheafify J (Type w)] [HasWeakSheafify J AddCommGrpCat.{max w a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) (S : SheafOfGradedSets.{w} J)

/-- The degree-`n` piece of the free graded module `A[S]`: the sheafification of the
presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.freePiece (n : ℤ) : SheafOfModules.{max w a} R :=
  Stacks.SheafOfModules.coeffPiece S A.piece n

/-- The degree-`n` piece of `A[S]` is the sheafification of the presentation. -/
theorem _root_.Stacks.SheafOfModules.freePiece_eq (n : ℤ) :
    Stacks.SheafOfModules.freePiece A S n = (PresheafOfModules.sheafification (𝟙 R.obj)).obj (Stacks.SheafOfModules.freePres A S n) := rfl

/-- The canonical morphism from the presentation to the degree-`n` piece of `A[S]`. -/
noncomputable def _root_.Stacks.SheafOfModules.freeUnit (n : ℤ) : Stacks.SheafOfModules.freePres A S n ⟶ (Stacks.SheafOfModules.freePiece A S n).val :=
  Stacks.SheafOfModules.coeffUnit S A.piece n

/-- The morphism from the presentation to its sheafification is locally surjective. -/
instance _root_.Stacks.SheafOfModules.instIsLocallySurjectiveFreeUnit (n : ℤ) : PresheafOfModules.IsLocallySurjective J (Stacks.SheafOfModules.freeUnit A S n) :=
  inferInstanceAs (PresheafOfModules.IsLocallySurjective J (Stacks.SheafOfModules.coeffUnit S A.piece n))

/-- The morphism from the presentation to its sheafification is locally injective. -/
instance _root_.Stacks.SheafOfModules.instIsLocallyInjectiveFreeUnit (n : ℤ) : PresheafOfModules.IsLocallyInjective J (Stacks.SheafOfModules.freeUnit A S n) :=
  inferInstanceAs (PresheafOfModules.IsLocallyInjective J (Stacks.SheafOfModules.coeffUnit S A.piece n))

/-- The underlying presheaf of abelian groups of a piece of `A[S]` is a sheaf. -/
theorem _root_.Stacks.SheafOfModules.freePiece_isSheaf (n : ℤ) : Presheaf.IsSheaf J (Stacks.SheafOfModules.freePiece A S n).val.presheaf :=
  (Stacks.SheafOfModules.freePiece A S n).isSheaf

/-- The morphism `freeUnit` is, on sections, the unit of the sheafification of the underlying
presheaf of abelian groups. -/
theorem _root_.Stacks.SheafOfModules.freeUnit_app_eq (n : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    (Stacks.SheafOfModules.freeUnit A S n).app U ζ =
      (CategoryTheory.toSheafify J (Stacks.SheafOfModules.freePres A S n).presheaf).app U ζ := rfl

/-- Transport along an equality of degrees commutes with the morphism to the sheafification. -/
theorem _root_.Stacks.SheafOfModules.freeUnit_heq {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) {ζ : Stacks.SheafOfModules.freeSections A S k U}
    {ζ' : Stacks.SheafOfModules.freeSections A S k' U} (hζ : HEq ζ ζ') :
    HEq ((Stacks.SheafOfModules.freeUnit A S k).app U ζ) ((Stacks.SheafOfModules.freeUnit A S k').app U ζ') := by
  subst h
  rw [eq_of_heq hζ]


/-- Transport along an equality of degrees commutes with the map to the sheafification. -/
theorem _root_.Stacks.SheafOfModules.castHom_freeUnit {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S k).obj U) :
    Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) h U ((Stacks.SheafOfModules.freeUnit A S k).app U ζ) =
      (Stacks.SheafOfModules.freeUnit A S k').app U (Stacks.SheafOfModules.freeCast A S h U ζ) := by
  subst h; rfl

/-- The map to the sheafification is additive, with its source written as a direct sum. -/
theorem _root_.Stacks.SheafOfModules.freeUnit_add (n : ℤ) (U : Cᵒᵖ) (ζ ζ' : Stacks.SheafOfModules.freeSections A S n U) :
    (Stacks.SheafOfModules.freeUnit A S n).app U (ζ + ζ') =
      (Stacks.SheafOfModules.freeUnit A S n).app U ζ + (Stacks.SheafOfModules.freeUnit A S n).app U ζ' :=
  map_add ((Stacks.SheafOfModules.freeUnit A S n).app U).hom ζ ζ'

/-- The map to the sheafification commutes with multiplication by an integer. -/
theorem _root_.Stacks.SheafOfModules.freeUnit_zsmul (n : ℤ) (U : Cᵒᵖ) (k : ℤ) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    (Stacks.SheafOfModules.freeUnit A S n).app U (k • ζ) = k • (Stacks.SheafOfModules.freeUnit A S n).app U ζ :=
  map_zsmul ((Stacks.SheafOfModules.freeUnit A S n).app U).hom k ζ

/-- **Two morphisms out of a piece of `A[S]` which agree on the image of the presentation are
equal.** The piece is the sheafification of the presentation and the map to it is locally
surjective, so a morphism out of it into any sheaf of modules is determined by its restriction
to the presentation. -/
theorem _root_.Stacks.SheafOfModules.freePiece_hom_ext {Z : SheafOfModules.{max w a} R} {n : ℤ}
    {φ ψ : Stacks.SheafOfModules.freePiece A S n ⟶ Z}
    (h : ∀ (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S n).obj U),
      φ.val.app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ) = ψ.val.app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ)) :
    φ = ψ :=
  Stacks.SheafOfModules.coeffPiece_hom_ext S h

/-- The action of homogeneous sections of `A` on the degree-`n` piece of `A[S]`: the unique
extension to the sheafification of the action on the presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.freeActBilin (n i : ℤ) :
    Stacks.BilinearMap (Stacks.SheafOfModules.freePiece A S n).val (A.piece i).val (Stacks.SheafOfModules.freePiece A S (n + i)).val :=
  Stacks.BilinearMap.extend (Stacks.SheafOfModules.freePiece A S (n + i)).isSheaf (Stacks.SheafOfModules.freeUnit A S n)
    (Stacks.SheafOfModules.postcompBilin (Stacks.SheafOfModules.presActBilin A S n i) (Stacks.SheafOfModules.freeUnit A S (n + i)))

/-- On the image of the presentation, the action `freeActBilin` is the image of the action
`presAct` on the presentation. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeActBilin_unit (n i : ℤ) (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S n).obj U)
    (b : (A.piece i).val.obj U) :
    (Stacks.SheafOfModules.freeActBilin A S n i).app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ) b =
      (Stacks.SheafOfModules.freeUnit A S (n + i)).app U (Stacks.SheafOfModules.presAct A S n i U ζ b) :=
  Stacks.BilinearMap.extendVal_app (Stacks.SheafOfModules.freePiece A S (n + i)).isSheaf (Stacks.SheafOfModules.freeUnit A S n)
    (Stacks.SheafOfModules.postcompBilin (Stacks.SheafOfModules.presActBilin A S n i) (Stacks.SheafOfModules.freeUnit A S (n + i))) ζ b

/-- The value of the action of `A` on `A[S]`, computed on a local lift of its module argument
to the presentation. -/
theorem _root_.Stacks.SheafOfModules.freeActBilin_lift (n i : ℤ) (U : Cᵒᵖ) (x : (Stacks.SheafOfModules.freePiece A S n).val.obj U)
    (b : (A.piece i).val.obj U) {Y : Cᵒᵖ} (f : U ⟶ Y) (m : (Stacks.SheafOfModules.freePres A S n).obj Y)
    (hm : (Stacks.SheafOfModules.freeUnit A S n).app Y m = (Stacks.SheafOfModules.freePiece A S n).val.map f x) :
    sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + i)).val f ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) =
      (Stacks.SheafOfModules.freeUnit A S (n + i)).app Y
        (Stacks.SheafOfModules.presAct A S n i Y m (sectionRestrict (A.piece i).val f b)) :=
  ((Stacks.SheafOfModules.freeActBilin A S n i).naturality f x b).trans
    ((congrArg (fun z => (Stacks.SheafOfModules.freeActBilin A S n i).app Y z
        (sectionRestrict (A.piece i).val f b)) hm).symm.trans
      (Stacks.SheafOfModules.freeActBilin_unit A S n i Y m (sectionRestrict (A.piece i).val f b)))

/-- The unit of `A` acts as the identity on `A[S]`. -/
theorem _root_.Stacks.SheafOfModules.freeActBilin_one (n : ℤ) (U : Cᵒᵖ) (x : (Stacks.SheafOfModules.freePiece A S n).val.obj U) :
    HEq ((Stacks.SheafOfModules.freeActBilin A S n 0).app U x (A.one.eval U)) x := by
  refine Stacks.SheafOfModules.Cofree.heq_of_castHom_eq (X := Stacks.SheafOfModules.freePiece A S) (add_zero n) U ?_
  refine Stacks.eq_of_forall_lift (Stacks.SheafOfModules.freePiece A S n).isSheaf.isSeparated (Stacks.SheafOfModules.freeUnit A S n) x _ _ ?_
  intro Y f m hm
  calc sectionRestrict (Stacks.SheafOfModules.freePiece A S n).val f
        (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) U ((Stacks.SheafOfModules.freeActBilin A S n 0).app U x (A.one.eval U)))
      = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) Y (sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + 0)).val f
          ((Stacks.SheafOfModules.freeActBilin A S n 0).app U x (A.one.eval U))) :=
        Stacks.SheafOfModules.sectionRestrict_castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) f _
    _ = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) Y ((Stacks.SheafOfModules.freeUnit A S (n + 0)).app Y
          (Stacks.SheafOfModules.presAct A S n 0 Y m (sectionRestrict (A.piece 0).val f (A.one.eval U)))) :=
        congrArg (fun z => Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) Y z)
          (Stacks.SheafOfModules.freeActBilin_lift A S n 0 U x (A.one.eval U) f m hm)
    _ = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) Y
          ((Stacks.SheafOfModules.freeUnit A S (n + 0)).app Y (Stacks.SheafOfModules.presAct A S n 0 Y m (A.one.eval Y))) :=
        congrArg (fun z => Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_zero n) Y
          ((Stacks.SheafOfModules.freeUnit A S (n + 0)).app Y (Stacks.SheafOfModules.presAct A S n 0 Y m z)))
          (PresheafOfModules.sections_property A.one f)
    _ = (Stacks.SheafOfModules.freeUnit A S n).app Y
          (Stacks.SheafOfModules.freeCast A S (add_zero n) Y (Stacks.SheafOfModules.presAct A S n 0 Y m (A.one.eval Y))) :=
        Stacks.SheafOfModules.castHom_freeUnit A S (add_zero n) Y _
    _ = (Stacks.SheafOfModules.freeUnit A S n).app Y m :=
        congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S n).app Y z) (Stacks.SheafOfModules.presAct_one A S n Y m)
    _ = sectionRestrict (Stacks.SheafOfModules.freePiece A S n).val f x := hm

/-- The action of `A` on `A[S]` is associative. -/
theorem _root_.Stacks.SheafOfModules.freeActBilin_assoc (n i j : ℤ) (U : Cᵒᵖ) (x : (Stacks.SheafOfModules.freePiece A S n).val.obj U)
    (b : (A.piece i).val.obj U) (c : (A.piece j).val.obj U) :
    HEq ((Stacks.SheafOfModules.freeActBilin A S (n + i) j).app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) c)
      ((Stacks.SheafOfModules.freeActBilin A S n (i + j)).app U x ((A.mul i j).app U b c)) := by
  refine Stacks.SheafOfModules.Cofree.heq_of_castHom_eq (X := Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) U ?_
  refine Stacks.eq_of_forall_lift (Stacks.SheafOfModules.freePiece A S (n + (i + j))).isSheaf.isSeparated
    (Stacks.SheafOfModules.freeUnit A S n) x _ _ ?_
  intro Y f m hm
  have hlift := Stacks.SheafOfModules.freeActBilin_lift A S n i U x b f m hm
  have hmul : (A.mul i j).app Y (sectionRestrict (A.piece i).val f b)
        (sectionRestrict (A.piece j).val f c) =
      sectionRestrict (A.piece (i + j)).val f ((A.mul i j).app U b c) :=
    ((A.mul i j).naturality f b c).symm
  change sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + (i + j))).val f
      (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) U
        ((Stacks.SheafOfModules.freeActBilin A S (n + i) j).app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) c)) =
    sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + (i + j))).val f
      ((Stacks.SheafOfModules.freeActBilin A S n (i + j)).app U x ((A.mul i j).app U b c))
  calc sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + (i + j))).val f
        (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) U
          ((Stacks.SheafOfModules.freeActBilin A S (n + i) j).app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) c))
      = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) Y
          (sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + i + j)).val f
            ((Stacks.SheafOfModules.freeActBilin A S (n + i) j).app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) c)) :=
        Stacks.SheafOfModules.sectionRestrict_castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) f _
    _ = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) Y ((Stacks.SheafOfModules.freeUnit A S (n + i + j)).app Y
          (Stacks.SheafOfModules.presAct A S (n + i) j Y (Stacks.SheafOfModules.presAct A S n i Y m (sectionRestrict (A.piece i).val f b))
            (sectionRestrict (A.piece j).val f c))) :=
        congrArg (fun z => Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) (add_assoc n i j) Y z)
          (Stacks.SheafOfModules.freeActBilin_lift A S (n + i) j U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x b) c f
            (Stacks.SheafOfModules.presAct A S n i Y m (sectionRestrict (A.piece i).val f b)) hlift.symm)
    _ = (Stacks.SheafOfModules.freeUnit A S (n + (i + j))).app Y (Stacks.SheafOfModules.freeCast A S (add_assoc n i j) Y
          (Stacks.SheafOfModules.presAct A S (n + i) j Y (Stacks.SheafOfModules.presAct A S n i Y m (sectionRestrict (A.piece i).val f b))
            (sectionRestrict (A.piece j).val f c))) := Stacks.SheafOfModules.castHom_freeUnit A S (add_assoc n i j) Y _
    _ = (Stacks.SheafOfModules.freeUnit A S (n + (i + j))).app Y (Stacks.SheafOfModules.presAct A S n (i + j) Y m
          ((A.mul i j).app Y (sectionRestrict (A.piece i).val f b)
            (sectionRestrict (A.piece j).val f c))) :=
        congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S (n + (i + j))).app Y z)
          (Stacks.SheafOfModules.presAct_assoc A S n i j Y m (sectionRestrict (A.piece i).val f b)
            (sectionRestrict (A.piece j).val f c))
    _ = (Stacks.SheafOfModules.freeUnit A S (n + (i + j))).app Y (Stacks.SheafOfModules.presAct A S n (i + j) Y m
          (sectionRestrict (A.piece (i + j)).val f ((A.mul i j).app U b c))) :=
        congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S (n + (i + j))).app Y
          (Stacks.SheafOfModules.presAct A S n (i + j) Y m z)) hmul
    _ = sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + (i + j))).val f
          ((Stacks.SheafOfModules.freeActBilin A S n (i + j)).app U x ((A.mul i j).app U b c)) :=
        (Stacks.SheafOfModules.freeActBilin_lift A S n (i + j) U x ((A.mul i j).app U b c) f m hm).symm

/-- **The free graded `A`-module on a sheaf of graded sets.** Its degree-`n` piece is the
sheafification of `U ↦ ⨁_{s ∈ S(U)} s · A^{n - deg s}(U)`. -/
@[sga "4 II 6.8" "more general"]
noncomputable def _root_.Stacks.SheafOfModules.freeGradedModule : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A where
  piece := Stacks.SheafOfModules.freePiece A S
  smul n i U := (Stacks.SheafOfModules.freeActBilin A S n i).app U
  smul_smul_left n i U r x y := (Stacks.SheafOfModules.freeActBilin A S n i).map_smul_left U r x y
  smul_smul_right n i U r x y := (Stacks.SheafOfModules.freeActBilin A S n i).map_smul_right U r x y
  smul_naturality n i {_ _} f x y := (Stacks.SheafOfModules.freeActBilin A S n i).naturality f x y
  smul_mul n i j U x y z := Stacks.SheafOfModules.freeActBilin_assoc A S n i j U x y z
  smul_one n U x := Stacks.SheafOfModules.freeActBilin_one A S n U x

/-- The degree-`n` piece of `A[S]` is `freePiece A S n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModule_piece (n : ℤ) : (Stacks.SheafOfModules.freeGradedModule A S).piece n =
    Stacks.SheafOfModules.freePiece A S n := rfl

/-- The action of `A` on `A[S]` is `freeActBilin`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModule_smul (n i : ℤ) (U : Cᵒᵖ) :
    (Stacks.SheafOfModules.freeGradedModule A S).smul n i U = (Stacks.SheafOfModules.freeActBilin A S n i).app U := rfl


/-- The canonical generator of `A[S]` attached to a homogeneous local section of `S`. -/
noncomputable def _root_.Stacks.SheafOfModules.freeGeneratorSection (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) : (Stacks.SheafOfModules.freePiece A S n).val.obj U :=
  (Stacks.SheafOfModules.freeUnit A S n).app U
    (Stacks.SheafOfModules.freeOf A S n U n s hs (Stacks.SheafOfModules.castHom A.piece (sub_self n).symm U (A.one.eval U)))

/-- **The generators of `A[S]` are a basis of the presentation**: the generator attached to a
local section `s` of degree `n` is the image of the summand `s · 1`. -/
theorem _root_.Stacks.SheafOfModules.freeGeneratorSection_eq (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) :
    Stacks.SheafOfModules.freeGeneratorSection A S n U s hs = (Stacks.SheafOfModules.freeUnit A S n).app U
      (Stacks.SheafOfModules.freeOf A S n U n s hs (Stacks.SheafOfModules.castHom A.piece (sub_self n).symm U (A.one.eval U))) := rfl

/-- The canonical generators of `A[S]`: one homogeneous generator for every homogeneous local
section of `S`. -/
noncomputable def _root_.Stacks.SheafOfModules.freeGenerator : Stacks.SheafOfModules.GradedGeneratorFamily S (Stacks.SheafOfModules.freeGradedModule A S) where
  app n U s hs := Stacks.SheafOfModules.freeGeneratorSection A S n U s hs
  naturality n {U V} f s hs hs' :=
    (PresheafOfModules.naturality_apply (Stacks.SheafOfModules.freeUnit A S n) f
        (Stacks.SheafOfModules.freeOf A S n U n s hs (Stacks.SheafOfModules.castHom A.piece (sub_self n).symm U (A.one.eval U)))).symm.trans
      (congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S n).app V z)
        ((Stacks.SheafOfModules.freeRestrict_freeOf A S n f n s hs _).trans
          (Stacks.SheafOfModules.freeOf_congr A S n V n (S.hasDegree_map f hs) hs' rfl
            ((Stacks.SheafOfModules.sectionRestrict_castHom A.piece (sub_self n).symm f _).trans
              (congrArg (fun z => Stacks.SheafOfModules.castHom A.piece (sub_self n).symm V z)
                (PresheafOfModules.sections_property A.one f))))))

/-- **The action of `A` on a generator of `A[S]`.** -/
theorem _root_.Stacks.SheafOfModules.freeActBilin_generator (n m : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) (a : (A.piece m).val.obj U) (h : m = n + m - n) :
    (Stacks.SheafOfModules.freeActBilin A S n m).app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs) a =
      (Stacks.SheafOfModules.freeUnit A S (n + m)).app U
        (Stacks.SheafOfModules.freeOf A S (n + m) U n s hs (Stacks.SheafOfModules.castHom A.piece h U a)) :=
  (Stacks.SheafOfModules.freeActBilin_unit A S n m U
      (Stacks.SheafOfModules.freeOf A S n U n s hs (Stacks.SheafOfModules.castHom A.piece (sub_self n).symm U (A.one.eval U))) a).trans
    (congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S (n + m)).app U z)
      ((Stacks.SheafOfModules.presAct_freeOf A S n m U n s hs _ a).trans
        (Stacks.SheafOfModules.freeOf_congr A S (n + m) U n hs hs rfl
          (Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (A.mul_one_cast n m U a)))))

/-- Every summand of the presentation is a generator acted on by a homogeneous section of
`A`. -/
theorem _root_.Stacks.SheafOfModules.freeUnit_freeOf (n j : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s j) (x : (A.piece (n - j)).val.obj U) (h : j + (n - j) = n) :
    Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) h U
        ((Stacks.SheafOfModules.freeActBilin A S j (n - j)).app U (Stacks.SheafOfModules.freeGeneratorSection A S j U s hs) x) =
      (Stacks.SheafOfModules.freeUnit A S n).app U (Stacks.SheafOfModules.freeOf A S n U j s hs x) :=
  (congrArg (fun z => Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece A S) h U z)
      (Stacks.SheafOfModules.freeActBilin_generator A S j (n - j) U s hs x (by omega))).trans
    ((Stacks.SheafOfModules.castHom_freeUnit A S h U _).trans
      (congrArg (fun z => (Stacks.SheafOfModules.freeUnit A S n).app U z)
        ((Stacks.SheafOfModules.freeCast_freeOf A S h U j s hs _ (by omega)).trans
          (Stacks.SheafOfModules.freeOf_congr A S n U j hs hs rfl
            ((Stacks.SheafOfModules.Cofree.castHom_castHom A.piece _ _ U x).trans
              (eq_of_heq (Stacks.SheafOfModules.heq_castHom A.piece _ U x)))))))

section Universal

variable (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) (g : Stacks.SheafOfModules.GradedGeneratorFamily S N)

/-- The morphism of sheaves of modules from `A[S]` to a graded module determined by a family
of generators. -/
noncomputable def _root_.Stacks.SheafOfModules.liftVal (n : ℤ) : Stacks.SheafOfModules.freePiece A S n ⟶ N.piece n :=
  ⟨(PresheafOfModules.sheafifyHomEquiv' (𝟙 R.obj)
      (CategoryTheory.toSheafify J (Stacks.SheafOfModules.freePres A S n).presheaf) (N.piece n).isSheaf).symm
    (Stacks.SheafOfModules.liftPres A S N g n)⟩

/-- On the image of the presentation, `liftVal` is `liftAdd`. -/
theorem _root_.Stacks.SheafOfModules.liftVal_unit (n : ℤ) (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres A S n).obj U) :
    (Stacks.SheafOfModules.liftVal A S N g n).val.app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ) =
      Stacks.SheafOfModules.liftAdd A S N g n U ζ :=
  Stacks.SheafOfModules.sheafifyHomEquiv'_symm_app_toSheafify (Stacks.SheafOfModules.liftPres A S N g n) U ζ

/-- **The lift of a family of generators to a homomorphism out of `A[S]`.** -/
noncomputable def _root_.Stacks.SheafOfModules.liftHom : Stacks.SheafOfModules.GradedModule.Hom (Stacks.SheafOfModules.freeGradedModule A S) N where
  app n := Stacks.SheafOfModules.liftVal A S N g n
  map_smul n i U x y := by
    refine Stacks.eq_of_forall_lift (N.piece (n + i)).isSheaf.isSeparated
      (Stacks.SheafOfModules.freeUnit A S n) x _ _ ?_
    intro Y f m hm
    change sectionRestrict (N.piece (n + i)).val f
        ((Stacks.SheafOfModules.liftVal A S N g (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x y)) =
      sectionRestrict (N.piece (n + i)).val f (N.smul n i U ((Stacks.SheafOfModules.liftVal A S N g n).val.app U x) y)
    calc sectionRestrict (N.piece (n + i)).val f
          ((Stacks.SheafOfModules.liftVal A S N g (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin A S n i).app U x y))
        = (Stacks.SheafOfModules.liftVal A S N g (n + i)).val.app Y
            (sectionRestrict (Stacks.SheafOfModules.freePiece A S (n + i)).val f
              ((Stacks.SheafOfModules.freeActBilin A S n i).app U x y)) :=
          (PresheafOfModules.naturality_apply (Stacks.SheafOfModules.liftVal A S N g (n + i)).val f _).symm
      _ = (Stacks.SheafOfModules.liftVal A S N g (n + i)).val.app Y ((Stacks.SheafOfModules.freeUnit A S (n + i)).app Y
            (Stacks.SheafOfModules.presAct A S n i Y m (sectionRestrict (A.piece i).val f y))) :=
          congrArg (fun z => (Stacks.SheafOfModules.liftVal A S N g (n + i)).val.app Y z)
            (Stacks.SheafOfModules.freeActBilin_lift A S n i U x y f m hm)
      _ = Stacks.SheafOfModules.liftAdd A S N g (n + i) Y (Stacks.SheafOfModules.presAct A S n i Y m
            (sectionRestrict (A.piece i).val f y)) :=
          Stacks.SheafOfModules.liftVal_unit A S N g (n + i) Y _
      _ = N.smul n i Y (Stacks.SheafOfModules.liftAdd A S N g n Y m) (sectionRestrict (A.piece i).val f y) :=
          Stacks.SheafOfModules.liftAdd_presAct A S N g n i Y m _
      _ = N.smul n i Y ((Stacks.SheafOfModules.liftVal A S N g n).val.app Y ((Stacks.SheafOfModules.freeUnit A S n).app Y m))
            (sectionRestrict (A.piece i).val f y) :=
          congrArg (fun z => N.smul n i Y z (sectionRestrict (A.piece i).val f y))
            (Stacks.SheafOfModules.liftVal_unit A S N g n Y m).symm
      _ = N.smul n i Y ((Stacks.SheafOfModules.liftVal A S N g n).val.app Y
            (sectionRestrict (Stacks.SheafOfModules.freePiece A S n).val f x))
            (sectionRestrict (A.piece i).val f y) :=
          congrArg (fun z => N.smul n i Y ((Stacks.SheafOfModules.liftVal A S N g n).val.app Y z)
            (sectionRestrict (A.piece i).val f y)) hm
      _ = N.smul n i Y (sectionRestrict (N.piece n).val f
            ((Stacks.SheafOfModules.liftVal A S N g n).val.app U x)) (sectionRestrict (A.piece i).val f y) :=
          congrArg (fun z => N.smul n i Y z (sectionRestrict (A.piece i).val f y))
            (PresheafOfModules.naturality_apply (Stacks.SheafOfModules.liftVal A S N g n).val f x)
      _ = sectionRestrict (N.piece (n + i)).val f
            (N.smul n i U ((Stacks.SheafOfModules.liftVal A S N g n).val.app U x) y) :=
          (N.smul_sectionRestrict n i f _ y).symm

/-- **The lift sends each generator of `A[S]` to the prescribed section.** -/
theorem _root_.Stacks.SheafOfModules.liftHom_generator (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) :
    ((Stacks.SheafOfModules.liftHom A S N g).app n).val.app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs) =
      g.app n U s hs :=
  (Stacks.SheafOfModules.liftVal_unit A S N g n U _).trans
    ((Stacks.SheafOfModules.liftAdd_freeOf A S N g n U n s hs _).trans
      ((congrArg (fun z => Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n n) U z)
          (Stacks.SheafOfModules.Cofree.smul_castHom_right N (sub_self n).symm U (g.app n U s hs)
            (A.one.eval U))).trans
        ((Stacks.SheafOfModules.Cofree.castHom_castHom N.piece _ _ U _).trans
          (eq_of_heq ((Stacks.SheafOfModules.heq_castHom N.piece _ U _).trans
            (N.smul_one n U (g.app n U s hs)))))))

/-- The composite of the map to the sheafification with a homomorphism out of `A[S]`, as an
additive map on the sections of the presentation. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.unitComp (f : Stacks.SheafOfModules.GradedModule.Hom (Stacks.SheafOfModules.freeGradedModule A S) N) (n : ℤ)
    (U : Cᵒᵖ) : Stacks.SheafOfModules.freeSections A S n U →+ ((N.piece n).val.obj U : Type max w a) :=
  (((f.app n).val.app U).hom.toAddMonoidHom).comp
    (((Stacks.SheafOfModules.freeUnit A S n).app U).hom.toAddMonoidHom)

/-- Two homomorphisms out of `A[S]` which agree on the generators agree on the image of the
presentation. -/
theorem _root_.Stacks.SheafOfModules.hom_app_freeUnit {f₁ f₂ : Stacks.SheafOfModules.GradedModule.Hom (Stacks.SheafOfModules.freeGradedModule A S) N}
    (h : ∀ (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n),
      (f₁.app n).val.app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs) =
        (f₂.app n).val.app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs))
    (n : ℤ) (U : Cᵒᵖ) (ζ : Stacks.SheafOfModules.freeSections A S n U) :
    (f₁.app n).val.app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ) =
      (f₂.app n).val.app U ((Stacks.SheafOfModules.freeUnit A S n).app U ζ) := by
  refine DFunLike.congr_fun (Stacks.SheafOfModules.freeSections_addHom_ext A S
    (φ := Stacks.SheafOfModules.unitComp A S N f₁ n U) (ψ := Stacks.SheafOfModules.unitComp A S N f₂ n U) ?_) ζ
  intro j s hs x
  refine Eq.trans (congrArg (fun z => (f₁.app n).val.app U z)
    (Stacks.SheafOfModules.freeUnit_freeOf A S n j U s hs x (Stacks.SheafOfModules.freeDegAdd n j)).symm) ?_
  refine Eq.trans (Stacks.SheafOfModules.GradedModule.app_castHom f₁ (Stacks.SheafOfModules.freeDegAdd n j) U _) ?_
  refine Eq.trans (congrArg (fun z => Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n j) U z)
    (f₁.map_smul j (n - j) U (Stacks.SheafOfModules.freeGeneratorSection A S j U s hs) x)) ?_
  refine Eq.trans (congrArg (fun z => Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n j) U
    (N.smul j (n - j) U z x)) (h j U s hs)) ?_
  refine Eq.trans ?_ (congrArg (fun z => (f₂.app n).val.app U z)
    (Stacks.SheafOfModules.freeUnit_freeOf A S n j U s hs x (Stacks.SheafOfModules.freeDegAdd n j)))
  refine Eq.trans ?_ (Stacks.SheafOfModules.GradedModule.app_castHom f₂ (Stacks.SheafOfModules.freeDegAdd n j) U _).symm
  exact (congrArg (fun z => Stacks.SheafOfModules.castHom N.piece (Stacks.SheafOfModules.freeDegAdd n j) U z)
    (f₂.map_smul j (n - j) U (Stacks.SheafOfModules.freeGeneratorSection A S j U s hs) x)).symm

/-- **Two homomorphisms out of `A[S]` agreeing on the generators are equal.** -/
theorem _root_.Stacks.SheafOfModules.freeGradedModule_hom_ext {f₁ f₂ : Stacks.SheafOfModules.GradedModule.Hom (Stacks.SheafOfModules.freeGradedModule A S) N}
    (h : ∀ (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n),
      (f₁.app n).val.app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs) =
        (f₂.app n).val.app U (Stacks.SheafOfModules.freeGeneratorSection A S n U s hs)) : f₁ = f₂ :=
  Stacks.SheafOfModules.GradedModule.Hom.ext fun n =>
    Stacks.SheafOfModules.freePiece_hom_ext A S fun U ζ => Stacks.SheafOfModules.hom_app_freeUnit A S N h n U ζ

/-- **The lift of a family of generators, followed by a homomorphism, is the lift of the pushed
family.** -/
theorem _root_.Stacks.SheafOfModules.liftHom_comp {M₁ M₂ : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A} (g₁ : Stacks.SheafOfModules.GradedGeneratorFamily S M₁)
    (φ : Stacks.SheafOfModules.GradedModule.Hom M₁ M₂) :
    Stacks.SheafOfModules.GradedModule.Hom.comp (Stacks.SheafOfModules.liftHom A S M₁ g₁) φ = Stacks.SheafOfModules.liftHom A S M₂ (g₁.map φ) :=
  Stacks.SheafOfModules.freeGradedModule_hom_ext A S M₂ fun n U s hs =>
    (congrArg (fun z => (φ.app n).val.app U z) (Stacks.SheafOfModules.liftHom_generator A S M₁ g₁ n U s hs)).trans
      (Stacks.SheafOfModules.liftHom_generator A S M₂ (g₁.map φ) n U s hs).symm

/-- **Every homomorphism out of `A[S]` is the lift of the family of generators it carries.** This
is `freeGradedModule_hom_ext` read as a statement about one homomorphism rather than two. -/
theorem _root_.Stacks.SheafOfModules.liftHom_map_freeGenerator {M₂ : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A}
    (Φ : Stacks.SheafOfModules.GradedModule.Hom (Stacks.SheafOfModules.freeGradedModule A S) M₂) :
    Stacks.SheafOfModules.liftHom A S M₂ ((Stacks.SheafOfModules.freeGenerator A S).map Φ) = Φ :=
  Stacks.SheafOfModules.freeGradedModule_hom_ext A S M₂ fun n U s hs =>
    Stacks.SheafOfModules.liftHom_generator A S M₂ ((Stacks.SheafOfModules.freeGenerator A S).map Φ) n U s hs

end Universal




end Sheafify

section DifferentialSheafify

variable [HasWeakSheafify J (Type w)] [HasWeakSheafify J AddCommGrpCat.{max w a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  (S : SheafOfGradedSets.{w} J) (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)

/-- **The differential of `D[S]`**: the unique extension to the sheafification of the
differential `dPres` of the presentation. -/
noncomputable def _root_.Stacks.SheafOfModules.freeD (n : ℤ) :
    Stacks.SheafOfModules.freePiece D.toGradedAlgebra S n ⟶ Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + 1) :=
  ⟨(PresheafOfModules.sheafifyHomEquiv' (𝟙 R.obj)
      (CategoryTheory.toSheafify J (Stacks.SheafOfModules.freePres D.toGradedAlgebra S n).presheaf)
      (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + 1)).isSheaf).symm
    (Stacks.SheafOfModules.dPresHom S D n ≫ Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1))⟩

/-- The differential of `D[S]` restricts to the differential of the presentation. -/
theorem _root_.Stacks.SheafOfModules.freeD_unit (n : ℤ) (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.freePres D.toGradedAlgebra S n).obj U) :
    (Stacks.SheafOfModules.freeD S D n).val.app U ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S n).app U ζ) =
      (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1)).app U (Stacks.SheafOfModules.dPres S D n U ζ) :=
  Stacks.SheafOfModules.sheafifyHomEquiv'_symm_app_toSheafify (Stacks.SheafOfModules.dPresHom S D n ≫ Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1))
    U ζ

/-- **The differential of `D[S]` is square-zero.** -/
theorem _root_.Stacks.SheafOfModules.freeD_freeD (n : ℤ) : Stacks.SheafOfModules.freeD S D n ≫ Stacks.SheafOfModules.freeD S D (n + 1) = 0 :=
  Stacks.SheafOfModules.freePiece_hom_ext D.toGradedAlgebra S fun U ζ =>
    (congrArg (fun z => (Stacks.SheafOfModules.freeD S D (n + 1)).val.app U z) (Stacks.SheafOfModules.freeD_unit S D n U ζ)).trans
      ((Stacks.SheafOfModules.freeD_unit S D (n + 1) U (Stacks.SheafOfModules.dPres S D n U ζ)).trans
        ((congrArg (fun z => (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1 + 1)).app U z)
            (Stacks.SheafOfModules.dPres_dPres S D n U ζ)).trans
          (map_zero ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1 + 1)).app U).hom)))

/-- **The Leibniz rule for the differential of `D[S]`.** -/
theorem _root_.Stacks.SheafOfModules.freeD_freeActBilin (n i : ℤ) (U : Cᵒᵖ)
    (x : (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S n).val.obj U)
    (b : (D.toGradedAlgebra.piece i).val.obj U) :
    (Stacks.SheafOfModules.freeD S D (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i).app U x b) =
      Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) U
          ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S (n + 1) i).app U ((Stacks.SheafOfModules.freeD S D n).val.app U x) b)
        + (Int.negOnePow n : ℤ) •
            Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm U
              ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n (i + 1)).app U x
                (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b)) := by
  refine Stacks.eq_of_forall_lift
    (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).isSheaf.isSeparated
    (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S n) x _ _ ?_
  intro Y f m hm
  have hdx : (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1)).app Y (Stacks.SheafOfModules.dPres S D n Y m) =
      sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + 1)).val f
        ((Stacks.SheafOfModules.freeD S D n).val.app U x) :=
    (Stacks.SheafOfModules.freeD_unit S D n Y m).symm.trans
      ((congrArg (fun z => (Stacks.SheafOfModules.freeD S D n).val.app Y z) hm).trans
        (PresheafOfModules.naturality_apply (Stacks.SheafOfModules.freeD S D n).val f x))
  have hbd : sectionRestrict (D.toGradedAlgebra.piece (i + 1)).val f
        (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b) =
      Root.SheafOfModules.homSections (D.complex.d i (i + 1)) Y
        (sectionRestrict (D.toGradedAlgebra.piece i).val f b) :=
    Stacks.SheafOfModules.homSections_naturality (D.complex.d i (i + 1)) f b
  change sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f
      ((Stacks.SheafOfModules.freeD S D (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i).app U x b)) =
    sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f
      (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) U
          ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S (n + 1) i).app U ((Stacks.SheafOfModules.freeD S D n).val.app U x) b)
        + (Int.negOnePow n : ℤ) •
            Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm U
              ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n (i + 1)).app U x
                (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b)))
  have hL : sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f
        ((Stacks.SheafOfModules.freeD S D (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i).app U x b)) =
      Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) Y
          ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1 + i)).app Y
            (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i Y (Stacks.SheafOfModules.dPres S D n Y m)
              (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))
        + (Int.negOnePow n : ℤ) •
            Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm Y
              ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + (i + 1))).app Y
                (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n (i + 1) Y m
                  (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) Y
                    (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))) :=
    calc sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f
          ((Stacks.SheafOfModules.freeD S D (n + i)).val.app U ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i).app U x b))
        = (Stacks.SheafOfModules.freeD S D (n + i)).val.app Y
            (sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i)).val f
              ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i).app U x b)) :=
          (PresheafOfModules.naturality_apply (Stacks.SheafOfModules.freeD S D (n + i)).val f _).symm
      _ = (Stacks.SheafOfModules.freeD S D (n + i)).val.app Y ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i)).app Y
            (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n i Y m
              (sectionRestrict (D.toGradedAlgebra.piece i).val f b))) :=
          congrArg (fun z => (Stacks.SheafOfModules.freeD S D (n + i)).val.app Y z)
            (Stacks.SheafOfModules.freeActBilin_lift D.toGradedAlgebra S n i U x b f m hm)
      _ = (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y
            (Stacks.SheafOfModules.dPres S D (n + i) Y (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n i Y m
              (sectionRestrict (D.toGradedAlgebra.piece i).val f b))) :=
          Stacks.SheafOfModules.freeD_unit S D (n + i) Y _
      _ = (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y
            (Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_right_comm n 1 i) Y
                (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i Y (Stacks.SheafOfModules.dPres S D n Y m)
                  (sectionRestrict (D.toGradedAlgebra.piece i).val f b))
              + (Int.negOnePow n : ℤ) •
                  Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_assoc n i 1).symm Y
                    (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n (i + 1) Y m
                      (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) Y
                        (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))) :=
          congrArg (fun z => (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y z)
            (Stacks.SheafOfModules.dPres_presAct S D n i Y m (sectionRestrict (D.toGradedAlgebra.piece i).val f b))
      _ = (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y
              (Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_right_comm n 1 i) Y
                (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i Y (Stacks.SheafOfModules.dPres S D n Y m)
                  (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))
            + (Int.negOnePow n : ℤ) • (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y
                (Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_assoc n i 1).symm Y
                  (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n (i + 1) Y m
                    (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) Y
                      (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))) :=
          (Stacks.SheafOfModules.freeUnit_add D.toGradedAlgebra S (n + i + 1) Y _ _).trans
            (congrArg (fun z => (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + i + 1)).app Y
                (Stacks.SheafOfModules.freeCast D.toGradedAlgebra S (add_right_comm n 1 i) Y
                  (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i Y (Stacks.SheafOfModules.dPres S D n Y m)
                    (sectionRestrict (D.toGradedAlgebra.piece i).val f b))) + z)
              (Stacks.SheafOfModules.freeUnit_zsmul D.toGradedAlgebra S (n + i + 1) Y _ _))
      _ = _ :=
          congrArg₂ (· + ·) (Stacks.SheafOfModules.castHom_freeUnit D.toGradedAlgebra S (add_right_comm n 1 i) Y _).symm
            (congrArg (fun z => (Int.negOnePow n : ℤ) • z)
              (Stacks.SheafOfModules.castHom_freeUnit D.toGradedAlgebra S (add_assoc n i 1).symm Y _).symm)
  have hR : sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f
        (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) U
            ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S (n + 1) i).app U ((Stacks.SheafOfModules.freeD S D n).val.app U x) b)
          + (Int.negOnePow n : ℤ) •
              Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm U
                ((Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n (i + 1)).app U x
                  (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b))) =
      Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) Y
          ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1 + i)).app Y
            (Stacks.SheafOfModules.presAct D.toGradedAlgebra S (n + 1) i Y (Stacks.SheafOfModules.dPres S D n Y m)
              (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))
        + (Int.negOnePow n : ℤ) •
            Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm Y
              ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + (i + 1))).app Y
                (Stacks.SheafOfModules.presAct D.toGradedAlgebra S n (i + 1) Y m
                  (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) Y
                    (sectionRestrict (D.toGradedAlgebra.piece i).val f b)))) := by
    rw [map_add (sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f),
      AddMonoidHom.map_zsmul (sectionRestrict (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + i + 1)).val f),
      Stacks.SheafOfModules.sectionRestrict_castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_right_comm n 1 i) f,
      Stacks.SheafOfModules.sectionRestrict_castHom (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (add_assoc n i 1).symm f,
      Stacks.SheafOfModules.freeActBilin_lift D.toGradedAlgebra S (n + 1) i U ((Stacks.SheafOfModules.freeD S D n).val.app U x) b f
        (Stacks.SheafOfModules.dPres S D n Y m) hdx,
      Stacks.SheafOfModules.freeActBilin_lift D.toGradedAlgebra S n (i + 1) U x
        (Root.SheafOfModules.homSections (D.complex.d i (i + 1)) U b) f m hm, hbd]
  exact hL.trans hR.symm

/-- The underlying cochain complex of the free differential graded module on `S`: the pieces of
`A[S]` for `A` the graded algebra underlying `D`, with the differential `freeD`. -/
noncomputable def _root_.Stacks.SheafOfModules.freeComplex : CochainComplex (SheafOfModules.{max w a} R) ℤ :=
  CochainComplex.of (Stacks.SheafOfModules.freePiece D.toGradedAlgebra S) (Stacks.SheafOfModules.freeD S D) (Stacks.SheafOfModules.freeD_freeD S D)

/-- **The free differential graded `D`-module on a sheaf of graded sets.** Its underlying graded
module is `D[S]` and its differential is the one for which every canonical generator is
closed. -/
noncomputable def _root_.Stacks.SheafOfModules.freeDGModule : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, max w a} D where
  complex := Stacks.SheafOfModules.freeComplex S D
  mul n i := Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i
  mul_assoc n i j U x y z := Stacks.SheafOfModules.freeActBilin_assoc D.toGradedAlgebra S n i j U x y z
  mul_one n U x := Stacks.SheafOfModules.freeActBilin_one D.toGradedAlgebra S n U x
  leibniz n i U x y := by
    rw [show (Stacks.SheafOfModules.freeComplex S D).d (n + i) (n + i + 1) = Stacks.SheafOfModules.freeD S D (n + i) from
        CochainComplex.of_d _ _ (n + i),
      show (Stacks.SheafOfModules.freeComplex S D).d n (n + 1) = Stacks.SheafOfModules.freeD S D n from CochainComplex.of_d _ _ n,
      ← Stacks.SheafOfModules.castHom_apply, ← Stacks.SheafOfModules.castHom_apply]
    exact Stacks.SheafOfModules.freeD_freeActBilin S D n i U x y

/-- The degree-`n` term of the complex of `D[S]` is `freePiece D.toGradedAlgebra S n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeDGModule_complex_X (n : ℤ) :
    (Stacks.SheafOfModules.freeDGModule S D).complex.X n = Stacks.SheafOfModules.freePiece D.toGradedAlgebra S n := rfl

/-- The multiplication of `D[S]` is the action `freeActBilin` of `D` on `A[S]`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeDGModule_mul (n i : ℤ) :
    (Stacks.SheafOfModules.freeDGModule S D).mul n i = Stacks.SheafOfModules.freeActBilin D.toGradedAlgebra S n i := rfl

/-- The differential of the complex of `D[S]` from degree `n` to `n + 1` is `freeD S D n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeDGModule_complex_d (n : ℤ) :
    (Stacks.SheafOfModules.freeDGModule S D).complex.d n (n + 1) = Stacks.SheafOfModules.freeD S D n :=
  CochainComplex.of_d _ _ n

/-- **The differential graded module `D[S]` has `A[S]` as its underlying graded module**, where
`A` is the graded algebra underlying `D`: the pieces and the action are the same, not merely
isomorphic. This is the degreewise identification together with the identification of the
actions. -/
theorem _root_.Stacks.SheafOfModules.forgetToGradedModule_freeDGModule :
    (Stacks.SheafOfModules.forgetToGradedModule D).obj (Stacks.SheafOfModules.freeDGModule S D) = Stacks.SheafOfModules.freeGradedModule D.toGradedAlgebra S := rfl

/-- The degree-`n` piece of the differential graded module `D[S]` is the degree-`n` piece of
`A[S]`. -/
theorem _root_.Stacks.SheafOfModules.freeDGModule_piece (n : ℤ) :
    (Stacks.SheafOfModules.freeDGModule S D).complex.X n = (Stacks.SheafOfModules.freeGradedModule D.toGradedAlgebra S).piece n := rfl

/-- The action of `D` on the differential graded module `D[S]` is the action of `A` on `A[S]`. -/
theorem _root_.Stacks.SheafOfModules.freeDGModule_mul_app (n i : ℤ) (U : Cᵒᵖ) :
    ((Stacks.SheafOfModules.freeDGModule S D).mul n i).app U = (Stacks.SheafOfModules.freeGradedModule D.toGradedAlgebra S).smul n i U := rfl

/-- The action of `D` on `D[S]` and the action of `A` on `A[S]`, compared by `HEq` as the
source states it. The underlying equality `freeDGModule_mul_app` is available and is stronger:
the two degree families agree on the nose, so the two actions have the same type. -/
theorem _root_.Stacks.SheafOfModules.freeDGModule_mul_heq (n i : ℤ) (U : Cᵒᵖ) :
    HEq (((Stacks.SheafOfModules.freeDGModule S D).mul n i).app U)
      ((Stacks.SheafOfModules.freeGradedModule D.toGradedAlgebra S).smul n i U) :=
  heq_of_eq (Stacks.SheafOfModules.freeDGModule_mul_app S D n i U)

/-- **Every canonical generator of `D[S]` is closed.** This is what pins down the differential:
together with the Leibniz rule it forces `d (s · a) = (-1)^{deg s} s · d a`. -/
theorem _root_.Stacks.SheafOfModules.freeD_freeGeneratorSection (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) :
    (Stacks.SheafOfModules.freeD S D n).val.app U (Stacks.SheafOfModules.freeGeneratorSection D.toGradedAlgebra S n U s hs) = 0 := by
  have h1 : Root.SheafOfModules.homSections (D.complex.d 0 (0 + 1)) U (D.toGradedAlgebra.one.eval U) = 0 :=
    D.one_closed U
  have h2 : Root.SheafOfModules.homSections (D.complex.d (n - n) (n - n + 1)) U
        (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (sub_self n).symm U
          (D.toGradedAlgebra.one.eval U)) = 0 := by
    rw [Stacks.SheafOfModules.algD_castHom D (sub_self n).symm (by omega) U, h1, Stacks.SheafOfModules.Cofree.castHom_zero]
  have h3 : (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.freeOf D.toGradedAlgebra S (n + 1) U n s hs
      (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (Stacks.SheafOfModules.dDeg n n) U
        (Root.SheafOfModules.homSections (D.complex.d (n - n) (n - n + 1)) U
          (Stacks.SheafOfModules.castHom D.toGradedAlgebra.piece (sub_self n).symm U
            (D.toGradedAlgebra.one.eval U)))) = 0 := by
    rw [h2, Stacks.SheafOfModules.Cofree.castHom_zero, Stacks.SheafOfModules.freeOf_zero, smul_zero]
  refine Eq.trans (congrArg (fun z => (Stacks.SheafOfModules.freeD S D n).val.app U z)
    (Stacks.SheafOfModules.freeGeneratorSection_eq D.toGradedAlgebra S n U s hs)) ?_
  refine Eq.trans (Stacks.SheafOfModules.freeD_unit S D n U _) ?_
  refine Eq.trans (congrArg (fun z => (Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1)).app U z)
    ((Stacks.SheafOfModules.dPres_freeOf S D n U n s hs _).trans h3)) ?_
  exact map_zero ((Stacks.SheafOfModules.freeUnit D.toGradedAlgebra S (n + 1)).app U).hom

/-- The canonical generators of `D[S]` are closed, stated for the differential of the cochain
complex as the source's differential graded module field spells it. -/
theorem _root_.Stacks.SheafOfModules.freeDGModule_d_freeGenerator (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
    (hs : S.HasDegree U s n) :
    ((Stacks.SheafOfModules.freeDGModule S D).complex.d n (n + 1)).val.app U
        ((Stacks.SheafOfModules.freeGenerator D.toGradedAlgebra S).app n U s hs) = 0 :=
  (congrArg (fun φ : Stacks.SheafOfModules.freePiece D.toGradedAlgebra S n ⟶ Stacks.SheafOfModules.freePiece D.toGradedAlgebra S (n + 1) =>
      φ.val.app U ((Stacks.SheafOfModules.freeGenerator D.toGradedAlgebra S).app n U s hs))
    (Stacks.SheafOfModules.freeDGModule_complex_d S D n)).trans (Stacks.SheafOfModules.freeD_freeGeneratorSection S D n U s hs)

end DifferentialSheafify

section Bundle

variable [HasWeakSheafify J (Type w)] [HasWeakSheafify J AddCommGrpCat.{max w a}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]

/-- The free graded `A`-module on a sheaf of graded sets, packaged with everything that
characterizes it. -/
structure _root_.Stacks.SheafOfModules.FreeGradedModuleData (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) (S : SheafOfGradedSets.{w} J) where
  /-- The underlying graded `A`-module. -/
  module : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A
  /-- The degreewise presentation. -/
  presentation (n : ℤ) : PresheafOfModules.{max w a} R.obj
  /-- Its sections are the direct sum of the shifted pieces of `A`. -/
  presentation_obj (n : ℤ) (U : Cᵒᵖ) :
    (presentation n).obj U ≃ₗ[R.obj.obj U] Stacks.SheafOfModules.freeSections A S n U
  /-- Its restriction maps send a summand to the summand of the restricted generator. -/
  presentation_map (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (i : ℤ) (s : S.sheaf.obj.obj U)
      (hs : S.HasDegree U s i) (t : S.sheaf.obj.obj V) (ht : S.HasDegree V t i)
      (hst : S.sheaf.obj.map f s = t) (x : (A.piece (n - i)).val.obj U) :
    presentation_obj n V ((presentation n).map f
        ((presentation_obj n U).symm (Stacks.SheafOfModules.freeOf A S n U i s hs x))) =
      Stacks.SheafOfModules.freeOf A S n V i t ht (sectionRestrict (A.piece (n - i)).val f x)
  /-- Each piece of the module is the sheafification of the presentation. -/
  piece_iso (n : ℤ) :
    module.piece n ≅ (PresheafOfModules.sheafification (𝟙 R.obj)).obj (presentation n)
  /-- The canonical homogeneous generators. -/
  generator : Stacks.SheafOfModules.GradedGeneratorFamily S module
  /-- The generator of a section of degree `n` is the image of the summand `s · 1`. -/
  generator_is_basis (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n) :
    (piece_iso n).hom.val.app U (generator.app n U s hs) =
      (CategoryTheory.toSheafify J (presentation n).presheaf).app U
        ((presentation_obj n U).symm
          (Stacks.SheafOfModules.freeOf A S n U n s hs (Stacks.SheafOfModules.castHom A.piece (sub_self n).symm U (A.one.eval U))))
  /-- The action of a homogeneous section of `A` on a generator. -/
  action_on_generator (n m : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n)
      (b : (A.piece m).val.obj U) :
    (piece_iso (n + m)).hom.val.app U (module.smul n m U (generator.app n U s hs) b) =
      (CategoryTheory.toSheafify J (presentation (n + m)).presheaf).app U
        ((presentation_obj (n + m) U).symm
          (Stacks.SheafOfModules.freeOf A S (n + m) U n s hs (Stacks.SheafOfModules.castHom A.piece (by omega : m = n + m - n) U b)))
  /-- The homomorphism determined by a family of homogeneous generators. -/
  lift (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) (g : Stacks.SheafOfModules.GradedGeneratorFamily S N) :
    Stacks.SheafOfModules.GradedModule.Hom module N
  /-- It sends each generator to the prescribed section. -/
  lift_generator (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) (g : Stacks.SheafOfModules.GradedGeneratorFamily S N) (n : ℤ)
      (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n) :
    ((lift N g).app n).val.app U (generator.app n U s hs) = g.app n U s hs
  /-- Two homomorphisms agreeing on the generators are equal. -/
  hom_ext (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A) (f g : Stacks.SheafOfModules.GradedModule.Hom module N)
      (h : ∀ (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U) (hs : S.HasDegree U s n),
        (f.app n).val.app U (generator.app n U s hs) =
          (g.app n).val.app U (generator.app n U s hs)) : f = g
  /-- When `A` is the graded algebra underlying a differential graded algebra `D`, the free
  module carries the differential for which every generator is closed. -/
  differential (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) (h : D.toGradedAlgebra = A) :
    Stacks.SheafOfModules.DifferentialGradedModule.{t, a, max w a} D
  /-- It has the same graded pieces. -/
  differential_piece (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) (h : D.toGradedAlgebra = A)
      (n : ℤ) : (differential D h).complex.X n = module.piece n
  /-- It has the same action. -/
  differential_action (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) (h : D.toGradedAlgebra = A)
      (n m : ℤ) (U : Cᵒᵖ) :
    HEq (((differential D h).mul n m).app U) (module.smul n m U)
  /-- Every canonical generator is closed for it. -/
  differential_generator_closed (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)
      (h : D.toGradedAlgebra = A) (n : ℤ) (U : Cᵒᵖ) (s : S.sheaf.obj.obj U)
      (hs : S.HasDegree U s n) :
    ((differential D h).complex.d n (n + 1)).val.app U
        ((differential_piece D h n).symm ▸ generator.app n U s hs) = 0

variable (A : Stacks.SheafOfModules.GradedAlgebra.{t, a} R) (S : SheafOfGradedSets.{w} J)

/-- **The free graded `A`-module on a sheaf of graded sets**, with its presentation, its
generators, its universal property and — whenever `A` is the graded algebra underlying a
differential graded algebra — its closed-generator differential. -/
@[stacks 0FSF "free_graded_mathcal_a_module_mathcal_a_mathcal_s"]
noncomputable def _root_.Stacks.SheafOfModules.freeGradedModuleData : Stacks.SheafOfModules.FreeGradedModuleData A S where
  module := Stacks.SheafOfModules.freeGradedModule A S
  presentation := Stacks.SheafOfModules.freePres A S
  presentation_obj _ _ := LinearEquiv.refl _ _
  presentation_map := by
    intro n U V f i s hs t ht hst x
    subst hst
    exact Stacks.SheafOfModules.freePres_sectionRestrict_freeOf A S n f i s hs x
  piece_iso _ := Iso.refl _
  generator := Stacks.SheafOfModules.freeGenerator A S
  generator_is_basis n U s hs := Stacks.SheafOfModules.freeGeneratorSection_eq A S n U s hs
  action_on_generator n m U s hs b := Stacks.SheafOfModules.freeActBilin_generator A S n m U s hs b (by omega)
  lift N g := Stacks.SheafOfModules.liftHom A S N g
  lift_generator N g n U s hs := Stacks.SheafOfModules.liftHom_generator A S N g n U s hs
  hom_ext N _ _ h := Stacks.SheafOfModules.freeGradedModule_hom_ext A S N h
  differential D _ := Stacks.SheafOfModules.freeDGModule S D
  differential_piece D h n := by subst h; rfl
  differential_action D h n m U := by subst h; exact HEq.rfl
  differential_generator_closed D h n U s hs := by
    subst h
    exact Stacks.SheafOfModules.freeDGModule_d_freeGenerator S D n U s hs

/-- The graded module of `freeGradedModuleData A S` is `freeGradedModule A S`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModuleData_module :
    (Stacks.SheafOfModules.freeGradedModuleData A S).module = Stacks.SheafOfModules.freeGradedModule A S := rfl

/-- The degree-`n` presentation of `freeGradedModuleData A S` is `freePres A S n`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModuleData_presentation (n : ℤ) :
    (Stacks.SheafOfModules.freeGradedModuleData A S).presentation n = Stacks.SheafOfModules.freePres A S n := rfl

/-- The generators of `freeGradedModuleData A S` are the canonical generators
`freeGenerator A S`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModuleData_generator :
    (Stacks.SheafOfModules.freeGradedModuleData A S).generator = Stacks.SheafOfModules.freeGenerator A S := rfl

/-- The lift of a generator family provided by `freeGradedModuleData A S` is `liftHom`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModuleData_lift (N : Stacks.SheafOfModules.GradedModule.{t, a, max w a} A)
    (g : Stacks.SheafOfModules.GradedGeneratorFamily S N) :
    (Stacks.SheafOfModules.freeGradedModuleData A S).lift N g = Stacks.SheafOfModules.liftHom A S N g := rfl

/-- The differential graded module provided by `freeGradedModuleData A S` for a differential
graded algebra `D` with underlying graded algebra `A` is `freeDGModule S D`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.freeGradedModuleData_differential (D : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)
    (h : D.toGradedAlgebra = A) :
    (Stacks.SheafOfModules.freeGradedModuleData A S).differential D h = Stacks.SheafOfModules.freeDGModule S D := rfl

end Bundle

end SheafOfModules
