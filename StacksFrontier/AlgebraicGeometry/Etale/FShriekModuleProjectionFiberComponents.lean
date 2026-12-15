module

public import StacksFrontier.AlgebraicGeometry.Etale.FShriekModuleProjectionFiberGenerator

/-!
# The fibre comparison of the projection formula on a germ

Let `f : X ⟶ Y` be a locally quasi-finite morphism of a big étale site, let `Λ` be a commutative
ring, let `F` be a sheaf of `Λ`-modules on `X_étale` and `G` one on `Y_étale`. This file computes
the fibre comparison `AlgebraicGeometry.SmallEtale.modProjectionFiberIso` of [Stacks, Tag 0GKF]
on the germ at a geometric point `ȳ` of `Y` of a pure tensor, and then on the germ of a
generator `(Z, a)` of `f_{p!}F` tensored with a section `t` of `G`: the answer is the germ of the
supported section `a ⊗ f^{-1}t`, which is also where the source's recipe sends it.

## Main results

* `AlgebraicGeometry.SmallEtale.moduleFiberStalksIso_hom_apply`,
  `AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso_hom_apply` and
  `AlgebraicGeometry.SmallEtale.modProjectionFiberSummandsIso_hom_apply` — **the componentwise
  formulae for the three direct-sum legs of the fibre comparison**: two reindexings of a direct
  sum and the distributivity of a tensor product over it.
* `AlgebraicGeometry.SmallEtale.modProjectionFiberIso_hom_comp` — the fibre comparison with its
  first four legs exposed, the last two having been cancelled against the forward decomposition
  of the target's fibre.
* `AlgebraicGeometry.SmallEtale.modProjectionFiberIso_germ_tmul` — **the fibre comparison on the
  germ of a pure tensor**, componentwise.
* `AlgebraicGeometry.SmallEtale.modProjectionFiberIso_germ_generator` and
  `AlgebraicGeometry.SmallEtale.modFiniteSupportTensorBilinear_germ_generator` — **the two sides
  of the projection formula agree on the germ of a generator tensored with a germ.**
* `AlgebraicGeometry.SmallEtale.exists_modFiniteSupportGenerator_sum` — Stacks 0F6J for the
  `Λ`-linear finite-support direct image: every section of `f_{p!}F` over a test object is a
  finite sum of generators.

## Implementation notes

The two reindexing legs are `DirectSum.congrLinearEquiv`s, so their componentwise formulae hold
by `rfl`; the distributivity leg is a `TensorProduct.directSumLeft`, whose componentwise formula
is Mathlib's `TensorProduct.directSumLeft_tmul`. Comparing the three of them is then a matter of
`DFinsupp.ext`.

The last two legs of `AlgebraicGeometry.SmallEtale.modProjectionFiberIso` are the inverses of
the forward decomposition of the fibre of `f_{p!}(F ⊗_Λ f^{-1}G)`, so the identity is proved
after post-composing with that decomposition, which cancels them. That cancellation is
`Stacks.iso_trans_tail_cancel`, an identity between abstract isomorphisms, because `simp` cannot
rewrite the nested `Iso.trans` of the chain: the intermediate objects agree with their spellings
in the chain only up to unfolding a definition.

Nothing here carries a `stacks` attribute: this is the germ computation behind
[Stacks, Tag 0GKF], which is proved in
`StacksFrontier.AlgebraicGeometry.Etale.FShriekModuleProjectionIso`.

## References

* [Stacks Project, Tag 0GKF](https://stacks.math.columbia.edu/tag/0GKF)
* [Stacks Project, Tag 0F6J](https://stacks.math.columbia.edu/tag/0F6J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped DirectSum

namespace Stacks

/-- **A chain of six isomorphisms, with its last two legs cancelled.** If the last two legs of
the chain are the inverses of two isomorphisms, post-composing with those two leaves the first
four legs. Isolated as a statement about abstract isomorphisms so that it applies to terms whose
types agree only up to unfolding a definition. -/
public theorem iso_trans_tail_cancel {C : Type*} [Category* C] {W P Q R S T U : C}
    (a : W ≅ P) (b : P ≅ Q) (c : Q ≅ R) (d : R ≅ S) (e : T ≅ S) (g : U ≅ T) :
    (a ≪≫ b ≪≫ c ≪≫ d ≪≫ e.symm ≪≫ g.symm).hom ≫ g.hom ≫ e.hom =
      a.hom ≫ b.hom ≫ c.hom ≫ d.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end Stacks

namespace AlgebraicGeometry.SmallEtale

universe u v

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (Λ : Type (max (u + 1) v)) [CommRing Λ] {X Y : B.Scheme}
  (f : X ⟶ Y)

attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.moduleSheafMonoidal
attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat
attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.hasLimitsOfSizeModuleCatSmall
attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.preservesFilteredColimitsTensorLeftSmall
attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.preservesFilteredColimitsTensorRightSmall

variable [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

omit [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] in
/-- Componentwise formula for `moduleFiberStalksIso`. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso_hom_apply (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (z : ⨁ x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s,
      ((Stacks.AlgebraicGeometry.SmallEtale.moduleEtaleStalkFunctor.{u, v, max (u + 1) v} B Λ X
        (x.toGeometricPoint B f s)).obj F : Type _))
    (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F).hom z x =
      ((Stacks.AlgebraicGeometry.SmallEtale.moduleEtaleStalkIso.{u, v, max (u + 1) v} B Λ X
        (x.toGeometricPoint B f s)).app F).hom (z x) :=
  rfl

omit [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] in
/-- Componentwise formula for `modFiberStalksTensorIso`. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso_hom_apply (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ) (N : ModuleCat.{max (u + 1) v} Λ)
    (w : Stacks.AlgebraicGeometry.SmallEtale.modFiberStalks.{u, v, max (u + 1) v} B Λ f s F) (n : N)
    (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso.{u, v} B Λ f s F N).hom (w ⊗ₜ[Λ] n) x = w x ⊗ₜ[Λ] n := by
  let : DecidableEq (Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) := Classical.decEq _
  exact TensorProduct.directSumLeft_tmul Λ Λ w n x

omit [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] in
/-- Componentwise formula for `modProjectionFiberSummandsIso`. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandsIso_hom_apply (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (G : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B Y Λ)
    (z : ⨁ x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s,
      (((Stacks.AlgebraicGeometry.SmallEtale.modStalkFunctor.{u, v, max (u + 1) v} B Λ X (x.toGeometricPoint B f s)).obj F ⊗
        (Stacks.AlgebraicGeometry.SmallEtale.modStalkFunctor.{u, v, max (u + 1) v} B Λ Y s).obj G :
          ModuleCat.{max (u + 1) v} Λ) : Type _))
    (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandsIso.{u, v} B Λ f s F G).hom z x =
      (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandIso.{u, v} B Λ f s F G x).hom (z x) :=
  rfl

/-- The germ of a generator, read through both decompositions of the fibre, componentwise. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso_modFiniteSupportFiberIso_generator
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ) (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (U : (Stacks.AlgebraicGeometry.geometricPointFiber B Y.obj Y.property s).Elements) (E : Stacks.AlgebraicGeometry.SmallEtale.FiniteSupport B f U.obj)
    (a : (Stacks.AlgebraicGeometry.SmallEtale.finiteSupportDiagram B f ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F)
      U.obj).obj E) (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F).hom
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f F s).hom
          ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
            ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F)
            (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f F U.obj E a))) x =
      Stacks.AlgebraicGeometry.SmallEtale.modFiberComponent B Λ f F s U.obj U.val E a x := by
  rw [Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso_generator B Λ f F s U E a]
  exact Stacks.AlgebraicGeometry.SmallEtale.moduleEtaleStalkIso_fiberStalkComponent B Λ f F s U.obj U.val E a x

/-- The fibre comparison, with its first four legs exposed: the last two are the inverses of
the forward decomposition of the target's fibre and cancel against it. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso_hom_comp (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (G : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B Y Λ) :
    (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso.{u, v} B Λ f s F G).hom ≫
        (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f
          (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s).hom ≫
        (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s
          (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)).hom =
      (Functor.Monoidal.μIso
          ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).presheafFiber)
          ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) G.obj).inv ≫
        (tensorIso (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f F s ≪≫
          Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F) (Iso.refl _)).hom ≫
        (Stacks.AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso.{u, v} B Λ f s F
          ((Stacks.AlgebraicGeometry.SmallEtale.modStalkFunctor.{u, v, max (u + 1) v} B Λ Y s).obj G)).hom ≫
        (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandsIso.{u, v} B Λ f s F G).hom := by
  dsimp only [Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso]
  exact Stacks.iso_trans_tail_cancel _ _ _ _ _ _

/-- **The fibre comparison on the germ of a pure tensor**, componentwise: in the summand at a
point `x̄` of the geometric fibre the germ of `p ⊗ t` goes to the summandwise comparison applied
to the `x̄`-component of the germ of `p` tensored with the germ of `t`. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso_germ_tmul (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (G : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B Y Λ)
    (U : (Stacks.AlgebraicGeometry.geometricPointFiber B Y.obj Y.property s).Elements)
    (p : ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F).obj (op U.obj))
    (t : G.obj.obj (op U.obj)) (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s
          (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)).hom
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f
            (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s).hom
          ((Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso.{u, v} B Λ f s F G).hom
            ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
              ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F ⊗ G.obj)
              (p ⊗ₜ[Λ] t)))) x =
      (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandIso.{u, v} B Λ f s F G x).hom
        ((Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F).hom
            ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f F s).hom
              ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
                ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) p)) x ⊗ₜ[Λ]
          (Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val G.obj t) := by
  have hδ : (Functor.Monoidal.μIso
        ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).presheafFiber)
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) G.obj).inv
      ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F ⊗ G.obj) (p ⊗ₜ[Λ] t)) =
      (Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
          ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) p ⊗ₜ[Λ]
        (Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val G.obj t :=
    ConcreteCategory.congr_hom
      ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber_δ U.obj U.val
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) G.obj) (p ⊗ₜ[Λ] t)
  have h : ((Stacks.AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso.{u, v} B Λ f s F
          ((Stacks.AlgebraicGeometry.SmallEtale.modStalkFunctor.{u, v, max (u + 1) v} B Λ Y s).obj G)).hom
        ((tensorIso (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f F s ≪≫
            Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F) (Iso.refl _)).hom
          ((Functor.Monoidal.μIso
              ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).presheafFiber)
              ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) G.obj).inv
            ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
              ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F ⊗ G.obj)
              (p ⊗ₜ[Λ] t))))) x =
      (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s F).hom
          ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f F s).hom
            ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
              ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F) p)) x ⊗ₜ[Λ]
        (Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val G.obj t := by
    rw [hδ]
    exact Stacks.AlgebraicGeometry.SmallEtale.modFiberStalksTensorIso_hom_apply B Λ f s F _ _ _ x
  refine Eq.trans (DFunLike.congr_fun
    (ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso_hom_comp B Λ f s F G)
      ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F ⊗ G.obj)
        (p ⊗ₜ[Λ] t))) x) ?_
  exact congrArg (fun z => (Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandIso.{u, v} B Λ f s F G x).hom z) h

/-- **The fibre comparison on the germ of a generator tensored with a germ**, componentwise:
the germ of `(Z, a) ⊗ t` goes to the germ of the supported section `a ⊗ f^{-1}t`. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso_germ_generator (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (G : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B Y Λ)
    (U : (Stacks.AlgebraicGeometry.geometricPointFiber B Y.obj Y.property s).Elements) (E : Stacks.AlgebraicGeometry.SmallEtale.FiniteSupport B f U.obj)
    (a : (Stacks.AlgebraicGeometry.SmallEtale.finiteSupportDiagram B f ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F)
      U.obj).obj E) (t : G.obj.obj (op U.obj)) (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s
          (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)).hom
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f
            (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s).hom
          ((Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso.{u, v} B Λ f s F G).hom
            ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
              ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F ⊗ G.obj)
              (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f F U.obj E a ⊗ₜ[Λ] t)))) x =
      Stacks.AlgebraicGeometry.SmallEtale.modFiberComponent B Λ f (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s U.obj U.val E
        (Stacks.AlgebraicGeometry.SmallEtale.tensorSupportedSectionsHom B Λ F ((Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)
          (Stacks.AlgebraicGeometry.SmallEtale.baseChange B f U.obj) (Stacks.AlgebraicGeometry.SmallEtale.modPullbackUnitSection B Λ f G U.obj t) E.val
          (Stacks.AlgebraicGeometry.SmallEtale.finiteSupport_isLocallyClosed B f U.obj E) a) x := by
  rw [Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberIso_germ_tmul B Λ f s F G U _ t x,
    Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso_modFiniteSupportFiberIso_generator B Λ f F s U E a x]
  exact Stacks.AlgebraicGeometry.SmallEtale.modProjectionFiberSummandIso_germ B Λ f s F G U.obj U.val E a t x

/-- **The projection map on the germ of a generator tensored with a germ**, componentwise: the
recipe `(Z, a) ⊗ t ↦ (Z, a ⊗ f^{-1}t)` lands on the same germ. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportTensorBilinear_germ_generator (s : Stacks.AlgebraicGeometry.GeometricPoint Y.obj)
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ)
    (G : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B Y Λ)
    (U : (Stacks.AlgebraicGeometry.geometricPointFiber B Y.obj Y.property s).Elements) (E : Stacks.AlgebraicGeometry.SmallEtale.FiniteSupport B f U.obj)
    (a : (Stacks.AlgebraicGeometry.SmallEtale.finiteSupportDiagram B f ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F)
      U.obj).obj E) (t : G.obj.obj (op U.obj)) (x : Stacks.AlgebraicGeometry.SmallEtale.GeometricFiberPoint B f s) :
    (Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso.{u, v, max (u + 1) v} B Λ f s
          (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)).hom
        ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportFiberIso B Λ f
            (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s).hom
          ((Stacks.AlgebraicGeometry.geometricPointSitePoint B Y.obj Y.property s).toPresheafFiber U.obj U.val
            ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj
              (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G))
            (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportTensorBilinear B Λ f F G U.obj
              (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f F U.obj E a ⊗ₜ[Λ] t)))) x =
      Stacks.AlgebraicGeometry.SmallEtale.modFiberComponent B Λ f (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s U.obj U.val E
        (Stacks.AlgebraicGeometry.SmallEtale.tensorSupportedSectionsHom B Λ F ((Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)
          (Stacks.AlgebraicGeometry.SmallEtale.baseChange B f U.obj) (Stacks.AlgebraicGeometry.SmallEtale.modPullbackUnitSection B Λ f G U.obj t) E.val
          (Stacks.AlgebraicGeometry.SmallEtale.finiteSupport_isLocallyClosed B f U.obj E) a) x := by
  rw [show Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportTensorBilinear B Λ f F G U.obj
        (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f F U.obj E a ⊗ₜ[Λ] t) =
      Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) U.obj E
        (Stacks.AlgebraicGeometry.SmallEtale.tensorSupportedSectionsHom B Λ F ((Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G)
          (Stacks.AlgebraicGeometry.SmallEtale.baseChange B f U.obj) (Stacks.AlgebraicGeometry.SmallEtale.modPullbackUnitSection B Λ f G U.obj t) E.val
          (Stacks.AlgebraicGeometry.SmallEtale.finiteSupport_isLocallyClosed B f U.obj E) a) from
    ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportTensorHom_generator B Λ f F G U.obj t E) a]
  exact Stacks.AlgebraicGeometry.SmallEtale.moduleFiberStalksIso_modFiniteSupportFiberIso_generator B Λ f
    (F ⊗ (Stacks.AlgebraicGeometry.SmallEtale.modPullback.{u, v, max (u + 1) v} B Λ f).obj G) s U E _ x

/-- **Stacks 0F6J for the `Λ`-linear finite-support direct image.** Every section of `f_{p!}F`
over a test object is a finite sum of generators. -/
public theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.exists_modFiniteSupportGenerator_sum
    (F : Stacks.AlgebraicGeometry.SmallEtale.ModuleSheaf.{u, v, max (u + 1) v} B X Λ) (V : Stacks.AlgebraicGeometry.SmallEtale B Y.obj Y.property)
    (w : ((Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportPresheaf.{u, v, max (u + 1) v} B Λ f).obj F).obj (op V)) :
    ∃ (n : ℕ) (Z : Fin n → Stacks.AlgebraicGeometry.SmallEtale.FiniteSupport B f V)
      (a : ∀ i, (Stacks.AlgebraicGeometry.SmallEtale.finiteSupportDiagram B f
        ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V).obj (Z i)),
      w = ∑ i, Stacks.AlgebraicGeometry.SmallEtale.modFiniteSupportGenerator B Λ f F V (Z i) (a i) := by
  obtain ⟨n, Z, a, ha⟩ := Stacks.AlgebraicGeometry.SmallEtale.exists_finiteSupport_sum B f
    ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V
    (eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).property.obj_eq
      ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V) w)
  refine ⟨n, Z, a, ?_⟩
  have hid : eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
        (fun _ => inferInstance)).property.obj_eq
        ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V) ≫
      eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
        (fun _ => inferInstance)).property.obj_eq
        ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V).symm = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_refl]
  refine Eq.trans (show w = eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).property.obj_eq
      ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V).symm
        (eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
          (fun _ => inferInstance)).property.obj_eq
          ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V) w)
        from (ConcreteCategory.congr_hom hid w).symm) ?_
  rw [ha]
  exact map_sum (eqToHom ((Stacks.AlgebraicGeometry.SmallEtale.finiteSupportPushforward.{u, max (u + 1) v} B f
      (fun _ => inferInstance)).property.obj_eq
      ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V).symm).hom
    (fun i => colimit.ι (Stacks.AlgebraicGeometry.SmallEtale.finiteSupportDiagram B f
      ((Stacks.AlgebraicGeometry.SmallEtale.forgetModuleSheaf.{u, v, max (u + 1) v} B X Λ).obj F) V) (Z i) (a i)) Finset.univ

end AlgebraicGeometry.SmallEtale

end
