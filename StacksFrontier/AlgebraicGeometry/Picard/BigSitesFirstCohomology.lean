module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.LocallyRingedBigSites
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.AbelianSheaves
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EssentiallySmallInternalHom
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.PicardGroupOfARingedSiteGeneral

/-!
# First cohomology of the units on the big sites of a scheme

Let `S` be a scheme and let `τ` be one of the Zariski, étale, smooth, syntomic or fppf
topologies. The big `τ`-site of `S`, carrying the sheaf of global functions as its structure
sheaf, is a locally ringed site; feeding that to the identification of the first cohomology of
the units with the Picard group of a locally ringed site gives `H¹_τ(S, 𝐆_m) = Pic(𝒪_τ)`,
normalized on every invertible `𝒪_τ`-module by its torsor of local generators.

## Main results

* `Stacks.Picard.BigSites.bigZariskiH1UnitsAddEquivPicardGroup` and its étale, smooth, syntomic and
  fppf counterparts: the identifications `H¹_τ(S, 𝐆_m) = Pic(𝒪_τ)`.
* `Stacks.Picard.BigSites.bigZariskiH1UnitsAddEquivPicardGroup_symm_classOf` and its four
  counterparts: each identification sends the class of an invertible module to the cohomology
  class of its torsor of generators, which fixes the identification rather than only asserting
  that one exists.

## Implementation notes

These are instantiations of `Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'`,
the registered form of Tag 040E, which is stated for an arbitrary
`AlgebraicGeometry.RingedSite.{u, v, w}`; nothing about it is restated here. Its locally ringed
hypothesis is `AlgebraicGeometry.bigZariskiOverRingedSite_isLocallyRinged` and its four
counterparts.

A big site over `S` is an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`: its objects form a
`Type (u + 1)` while its morphisms and the sections of its structure sheaf are in `Type u`. The
three-universe form of Tag 040E asks the site to be essentially small in the universe of the
sections, which a slice of a cutoff category of schemes is. Sheafification of abelian presheaves
with sections in that universe, and the identification of the morphisms sheafification inverts
with the locally bijective ones, are already available for the five topologies; they are
restated here at the projections of the ringed sites, which instance search does not unfold, and
supplied on the slices, which is the form the Picard group of Tag 040B consumes.

`HasExt` is an instance binder rather than an instance, as in
`Stacks.Picard.SmallEtaleSite`: the universe in which the `Ext`-groups live is a parameter of
`HasExt` and is not determined by the site.

## References

* [Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E)
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 0GZV](https://stacks.math.columbia.edu/tag/0GZV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe t u

namespace Stacks.Picard.BigSites

/-! ### Sheafification on the slices of an essentially small site -/

/-- Abelian presheaves with sections in the smaller universe sheafify on every slice of an
essentially small site: a slice of an essentially small category is again essentially small. -/
public theorem hasSheafify_over_addCommGrp {C : Type (u + 1)} [Category.{u} C]
    [EssentiallySmall.{u} C] (J : GrothendieckTopology C) (U : C) :
    HasSheafify (J.over U) AddCommGrpCat.{u} :=
  have : EssentiallySmall.{u} (Over U) := Stacks.essentiallySmall_over.{u} U
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- On every slice of an essentially small site, the morphisms of abelian presheaves with
sections in the smaller universe which sheafification inverts are the locally bijective ones. -/
public theorem wEqualsLocallyBijective_over_addCommGrp {C : Type (u + 1)} [Category.{u} C]
    [EssentiallySmall.{u} C] (J : GrothendieckTopology C) (U : C) :
    (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  have : EssentiallySmall.{u} (Over U) := Stacks.essentiallySmall_over.{u} U
  .ofEssentiallySmall.{u} _

/-! ### The big Zariski site -/

section Zariski

variable (B : AlgebraicGeometry.BigZariskiSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves sheafify on every slice of the big Zariski ringed site over `S`. -/
public theorem zariskiHasSheafifyOver (U : (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).C) :
    HasSheafify ((AlgebraicGeometry.bigZariskiOverRingedSite B S hS).J.over U) AddCommGrpCat.{u} :=
  hasSheafify_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.zariskiHasSheafifyOver

/-- Sheafification on every slice of the big Zariski ringed site over `S` inverts exactly the
locally bijective morphisms of abelian presheaves. -/
public theorem zariskiWEqualsLocallyBijectiveOver (U : (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).C) :
    ((AlgebraicGeometry.bigZariskiOverRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.zariskiWEqualsLocallyBijectiveOver

/-- The abelian group structure on the Picard group of the big Zariski ringed site, named
because instance search does not find it through the universe constraints of a ringed site. -/
local instance zariskiPicardGroupAddCommGroup :
    AddCommGroup (Stacks.SheafOfModules.Picard.PicardGroup
      (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O).property) :=
  Stacks.SheafOfModules.Picard.instAddCommGroupPicardGroup
    (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O).property

variable [HasExt.{t} (Sheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).J AddCommGrpCat.{u})]

/-- **Tag 040E on the big Zariski site.** For a scheme `S` in a big Zariski site containing it
there is a canonical isomorphism of abelian groups `H¹_{Zar}(S, 𝐆_m) = Pic(𝒪_{Zar})` on the big
Zariski site over `S`. -/
public def bigZariskiH1UnitsAddEquivPicardGroup :
    Sheaf.H (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
        (AlgebraicGeometry.bigZariskiOverRingedSite B S hS)) 1 ≃+
      Stacks.SheafOfModules.Picard.PicardGroup (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O).property :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'
    (AlgebraicGeometry.bigZariskiOverRingedSite B S hS) (AlgebraicGeometry.bigZariskiOverRingedSite_isLocallyRinged B S hS)

/-- The identification on the big Zariski site is the canonical one: its inverse sends the class
of an invertible module to the first cohomology class of its torsor of local generators. -/
public theorem bigZariskiH1UnitsAddEquivPicardGroup_symm_classOf
    (L : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O))
    (hL : Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O).property L) :
    (bigZariskiH1UnitsAddEquivPicardGroup B S hS).symm
        (Stacks.SheafOfModules.Picard.classOf (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (AlgebraicGeometry.bigZariskiOverRingedSite B S hS).O).property L hL) =
      Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1
        (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
          (AlgebraicGeometry.bigZariskiOverRingedSite B S hS))
        (Quotient.mk (Stacks.Cohomology.Torsors.torsorSetoid
            (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
              (AlgebraicGeometry.bigZariskiOverRingedSite B S hS)))
          (Stacks.Cohomology.Torsors.Generators.generatorTorsor'
            (AlgebraicGeometry.bigZariskiOverRingedSite B S hS)
            (AlgebraicGeometry.bigZariskiOverRingedSite_isLocallyRinged B S hS) L hL).torsor) :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup_symm_classOf'
    (AlgebraicGeometry.bigZariskiOverRingedSite B S hS) (AlgebraicGeometry.bigZariskiOverRingedSite_isLocallyRinged B S hS) L hL

end Zariski

attribute [local instance] Stacks.Picard.BigSites.zariskiHasSheafifyOver

attribute [local instance] Stacks.Picard.BigSites.zariskiWEqualsLocallyBijectiveOver

/-! ### The big étale site -/

section Etale

variable (B : AlgebraicGeometry.BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves sheafify on every slice of the big étale ringed site over `S`. -/
public theorem etaleHasSheafifyOver (U : (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).C) :
    HasSheafify ((AlgebraicGeometry.bigEtaleOverRingedSite B S hS).J.over U) AddCommGrpCat.{u} :=
  hasSheafify_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.etaleHasSheafifyOver

/-- Sheafification on every slice of the big étale ringed site over `S` inverts exactly the
locally bijective morphisms of abelian presheaves. -/
public theorem etaleWEqualsLocallyBijectiveOver (U : (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).C) :
    ((AlgebraicGeometry.bigEtaleOverRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.etaleWEqualsLocallyBijectiveOver

/-- The abelian group structure on the Picard group of the big étale ringed site, named because
instance search does not find it through the universe constraints of a ringed site. -/
local instance etalePicardGroupAddCommGroup :
    AddCommGroup (Stacks.SheafOfModules.Picard.PicardGroup
      (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O).property) :=
  Stacks.SheafOfModules.Picard.instAddCommGroupPicardGroup
    (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O).property

variable [HasExt.{t} (Sheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).J AddCommGrpCat.{u})]

/-- **Tag 040E on the big étale site.** For a scheme `S` in a big étale site containing it there
is a canonical isomorphism of abelian groups `H¹_{étale}(S, 𝐆_m) = Pic(𝒪_{étale})` on the big
étale site over `S`. -/
public def bigEtaleH1UnitsAddEquivPicardGroup :
    Sheaf.H (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
        (AlgebraicGeometry.bigEtaleOverRingedSite B S hS)) 1 ≃+
      Stacks.SheafOfModules.Picard.PicardGroup (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O).property :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'
    (AlgebraicGeometry.bigEtaleOverRingedSite B S hS) (AlgebraicGeometry.bigEtaleOverRingedSite_isLocallyRinged B S hS)

/-- The identification on the big étale site is the canonical one: its inverse sends the class of
an invertible module to the first cohomology class of its torsor of local generators. -/
public theorem bigEtaleH1UnitsAddEquivPicardGroup_symm_classOf
    (L : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O))
    (hL : Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O).property L) :
    (bigEtaleH1UnitsAddEquivPicardGroup B S hS).symm
        (Stacks.SheafOfModules.Picard.classOf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (AlgebraicGeometry.bigEtaleOverRingedSite B S hS).O).property L hL) =
      Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1
        (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf (AlgebraicGeometry.bigEtaleOverRingedSite B S hS))
        (Quotient.mk (Stacks.Cohomology.Torsors.torsorSetoid
            (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
              (AlgebraicGeometry.bigEtaleOverRingedSite B S hS)))
          (Stacks.Cohomology.Torsors.Generators.generatorTorsor' (AlgebraicGeometry.bigEtaleOverRingedSite B S hS)
            (AlgebraicGeometry.bigEtaleOverRingedSite_isLocallyRinged B S hS) L hL).torsor) :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup_symm_classOf'
    (AlgebraicGeometry.bigEtaleOverRingedSite B S hS) (AlgebraicGeometry.bigEtaleOverRingedSite_isLocallyRinged B S hS) L hL

end Etale

attribute [local instance] Stacks.Picard.BigSites.etaleHasSheafifyOver

attribute [local instance] Stacks.Picard.BigSites.etaleWEqualsLocallyBijectiveOver

/-! ### The big smooth site -/

section Smooth

variable (B : AlgebraicGeometry.BigSmoothSite.{u}) (S : Scheme.{u}) (hS : (AlgebraicGeometry.Scheme.size S) < B.cutoff)

/-- Abelian presheaves sheafify on every slice of the big smooth ringed site over `S`. -/
public theorem smoothHasSheafifyOver (U : (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).C) :
    HasSheafify ((AlgebraicGeometry.bigSmoothOverRingedSite B S hS).J.over U) AddCommGrpCat.{u} :=
  hasSheafify_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.smoothHasSheafifyOver

/-- Sheafification on every slice of the big smooth ringed site over `S` inverts exactly the
locally bijective morphisms of abelian presheaves. -/
public theorem smoothWEqualsLocallyBijectiveOver (U : (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).C) :
    ((AlgebraicGeometry.bigSmoothOverRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.smoothWEqualsLocallyBijectiveOver

/-- The abelian group structure on the Picard group of the big smooth ringed site, named because
instance search does not find it through the universe constraints of a ringed site. -/
local instance smoothPicardGroupAddCommGroup :
    AddCommGroup (Stacks.SheafOfModules.Picard.PicardGroup
      (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O).property) :=
  Stacks.SheafOfModules.Picard.instAddCommGroupPicardGroup
    (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O).property

variable [HasExt.{t} (Sheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).J AddCommGrpCat.{u})]

/-- **Tag 040E on the big smooth site.** For a scheme `S` in a big smooth site containing it
there is a canonical isomorphism of abelian groups `H¹_{smooth}(S, 𝐆_m) = Pic(𝒪_{smooth})` on the
big smooth site over `S`. -/
public def bigSmoothH1UnitsAddEquivPicardGroup :
    Sheaf.H (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
        (AlgebraicGeometry.bigSmoothOverRingedSite B S hS)) 1 ≃+
      Stacks.SheafOfModules.Picard.PicardGroup (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O).property :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'
    (AlgebraicGeometry.bigSmoothOverRingedSite B S hS) (AlgebraicGeometry.bigSmoothOverRingedSite_isLocallyRinged B S hS)

/-- The identification on the big smooth site is the canonical one: its inverse sends the class
of an invertible module to the first cohomology class of its torsor of local generators. -/
public theorem bigSmoothH1UnitsAddEquivPicardGroup_symm_classOf
    (L : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O))
    (hL : Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O).property L) :
    (bigSmoothH1UnitsAddEquivPicardGroup B S hS).symm
        (Stacks.SheafOfModules.Picard.classOf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (AlgebraicGeometry.bigSmoothOverRingedSite B S hS).O).property L hL) =
      Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1
        (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf (AlgebraicGeometry.bigSmoothOverRingedSite B S hS))
        (Quotient.mk (Stacks.Cohomology.Torsors.torsorSetoid
            (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
              (AlgebraicGeometry.bigSmoothOverRingedSite B S hS)))
          (Stacks.Cohomology.Torsors.Generators.generatorTorsor' (AlgebraicGeometry.bigSmoothOverRingedSite B S hS)
            (AlgebraicGeometry.bigSmoothOverRingedSite_isLocallyRinged B S hS) L hL).torsor) :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup_symm_classOf'
    (AlgebraicGeometry.bigSmoothOverRingedSite B S hS) (AlgebraicGeometry.bigSmoothOverRingedSite_isLocallyRinged B S hS) L hL

end Smooth

attribute [local instance] Stacks.Picard.BigSites.smoothHasSheafifyOver

attribute [local instance] Stacks.Picard.BigSites.smoothWEqualsLocallyBijectiveOver

/-! ### The big syntomic site -/

section Syntomic

variable (B : AlgebraicGeometry.BigSyntomicSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves sheafify on every slice of the big syntomic ringed site over `S`. -/
public theorem syntomicHasSheafifyOver (U : (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).C) :
    HasSheafify ((AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).J.over U) AddCommGrpCat.{u} :=
  hasSheafify_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.syntomicHasSheafifyOver

/-- Sheafification on every slice of the big syntomic ringed site over `S` inverts exactly the
locally bijective morphisms of abelian presheaves. -/
public theorem syntomicWEqualsLocallyBijectiveOver (U : (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).C) :
    ((AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.syntomicWEqualsLocallyBijectiveOver

/-- The abelian group structure on the Picard group of the big syntomic ringed site, named
because instance search does not find it through the universe constraints of a ringed site. -/
local instance syntomicPicardGroupAddCommGroup :
    AddCommGroup (Stacks.SheafOfModules.Picard.PicardGroup
      (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O).property) :=
  Stacks.SheafOfModules.Picard.instAddCommGroupPicardGroup
    (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O).property

variable [HasExt.{t} (Sheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).J AddCommGrpCat.{u})]

/-- **Tag 040E on the big syntomic site.** For a scheme `S` in a big syntomic site containing it
there is a canonical isomorphism of abelian groups `H¹_{syntomic}(S, 𝐆_m) = Pic(𝒪_{syntomic})` on
the big syntomic site over `S`. -/
public def bigSyntomicH1UnitsAddEquivPicardGroup :
    Sheaf.H (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
        (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS)) 1 ≃+
      Stacks.SheafOfModules.Picard.PicardGroup (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O).property :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'
    (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS) (AlgebraicGeometry.bigSyntomicOverRingedSite_isLocallyRinged B S hS)

/-- The identification on the big syntomic site is the canonical one: its inverse sends the class
of an invertible module to the first cohomology class of its torsor of local generators. -/
public theorem bigSyntomicH1UnitsAddEquivPicardGroup_symm_classOf
    (L : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O))
    (hL : Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O).property L) :
    (bigSyntomicH1UnitsAddEquivPicardGroup B S hS).symm
        (Stacks.SheafOfModules.Picard.classOf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS).O).property L hL) =
      Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1
        (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS))
        (Quotient.mk (Stacks.Cohomology.Torsors.torsorSetoid
            (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
              (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS)))
          (Stacks.Cohomology.Torsors.Generators.generatorTorsor'
            (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS)
            (AlgebraicGeometry.bigSyntomicOverRingedSite_isLocallyRinged B S hS) L hL).torsor) :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup_symm_classOf'
    (AlgebraicGeometry.bigSyntomicOverRingedSite B S hS) (AlgebraicGeometry.bigSyntomicOverRingedSite_isLocallyRinged B S hS) L hL

end Syntomic

attribute [local instance] Stacks.Picard.BigSites.syntomicHasSheafifyOver

attribute [local instance] Stacks.Picard.BigSites.syntomicWEqualsLocallyBijectiveOver

/-! ### The big fppf site -/

section Fppf

variable (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves sheafify on every slice of the big fppf ringed site over `S`. -/
public theorem fppfHasSheafifyOver (U : (AlgebraicGeometry.bigFppfOverRingedSite B S hS).C) :
    HasSheafify ((AlgebraicGeometry.bigFppfOverRingedSite B S hS).J.over U) AddCommGrpCat.{u} :=
  hasSheafify_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.fppfHasSheafifyOver

/-- Sheafification on every slice of the big fppf ringed site over `S` inverts exactly the
locally bijective morphisms of abelian presheaves. -/
public theorem fppfWEqualsLocallyBijectiveOver (U : (AlgebraicGeometry.bigFppfOverRingedSite B S hS).C) :
    ((AlgebraicGeometry.bigFppfOverRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective_over_addCommGrp _ U

attribute [local instance] Stacks.Picard.BigSites.fppfWEqualsLocallyBijectiveOver

/-- The abelian group structure on the Picard group of the big fppf ringed site, named because
instance search does not find it through the universe constraints of a ringed site. -/
local instance fppfPicardGroupAddCommGroup :
    AddCommGroup (Stacks.SheafOfModules.Picard.PicardGroup
      (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O).property) :=
  Stacks.SheafOfModules.Picard.instAddCommGroupPicardGroup
    (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O.obj
    (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O).property

variable [HasExt.{t} (Sheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).J AddCommGrpCat.{u})]

/-- **Tag 040E on the big fppf site.** For a scheme `S` in a big fppf site containing it there is
a canonical isomorphism of abelian groups `H¹_{fppf}(S, 𝐆_m) = Pic(𝒪_{fppf})` on the big fppf
site over `S`. -/
public def bigFppfH1UnitsAddEquivPicardGroup :
    Sheaf.H (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
        (AlgebraicGeometry.bigFppfOverRingedSite B S hS)) 1 ≃+
      Stacks.SheafOfModules.Picard.PicardGroup (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O).property :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup'
    (AlgebraicGeometry.bigFppfOverRingedSite B S hS) (AlgebraicGeometry.bigFppfOverRingedSite_isLocallyRinged B S hS)

/-- The identification on the big fppf site is the canonical one: its inverse sends the class of
an invertible module to the first cohomology class of its torsor of local generators. -/
public theorem bigFppfH1UnitsAddEquivPicardGroup_symm_classOf
    (L : SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O))
    (hL : Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O.obj
      (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O).property L) :
    (bigFppfH1UnitsAddEquivPicardGroup B S hS).symm
        (Stacks.SheafOfModules.Picard.classOf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS).O).property L hL) =
      Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1
        (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf (AlgebraicGeometry.bigFppfOverRingedSite B S hS))
        (Quotient.mk (Stacks.Cohomology.Torsors.torsorSetoid
            (Stacks.Cohomology.Torsors.Generators.unitsAddSheaf
              (AlgebraicGeometry.bigFppfOverRingedSite B S hS)))
          (Stacks.Cohomology.Torsors.Generators.generatorTorsor' (AlgebraicGeometry.bigFppfOverRingedSite B S hS)
            (AlgebraicGeometry.bigFppfOverRingedSite_isLocallyRinged B S hS) L hL).torsor) :=
  Stacks.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup_symm_classOf'
    (AlgebraicGeometry.bigFppfOverRingedSite B S hS) (AlgebraicGeometry.bigFppfOverRingedSite_isLocallyRinged B S hS) L hL

end Fppf

end Stacks.Picard.BigSites

end
