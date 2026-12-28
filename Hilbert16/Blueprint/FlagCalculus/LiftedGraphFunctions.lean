import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
/-!
# Joint lifted graph functions

All solved coordinates share one local room and determination. Scalar
coordinates retain the same representatives, and local graph identities
transport their full independent-coordinate germs.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {d q : ℕ}

/-- A joint smooth graph in independent inputs, with one retained
determination for all its coordinates. -/
structure LiftedVectorFunction (Tag : Type) (d q : ℕ) where
  Representative : Type
  tag : Representative → Tag
  domain : Representative → Set (ComplexSpace d)
  domain_open : ∀ r, IsOpen (domain r)
  value : Representative → ComplexSpace d → ComplexSpace q
  /-- All finite independent jets of each band sheet.
  Source: 04-calculus.tex:218–221,915–921,998–1004. -/
  smooth : ∀ r, ContDiffOn ℝ (⊤ : ℕ∞) (value r) (domain r)
  overlap : ∀ r s, tag r = tag s → Set.EqOn (value r) (value s) (domain r ∩ domain s)

/-- A scalar coordinate uses exactly the joint room and lift. -/
def LiftedVectorFunction.coordinate (G : LiftedVectorFunction Tag d q) (i : Fin q) :
    LiftedFunction Tag d where
  Representative := G.Representative
  tag := G.tag
  domain := G.domain
  domain_open := G.domain_open
  value := fun r y => G.value r y i
  smooth := fun r => (contDiffOn_pi.mp (G.smooth r)) i
  overlap := fun r s h _y hy => congrFun (G.overlap r s h hy) i

structure VectorRepresentativeAt (G : LiftedVectorFunction Tag d q)
    (lift : Tag) (y : ComplexSpace d) where
  representative : G.Representative
  contains : y ∈ G.domain representative
  same_lift : G.tag representative = lift

def VectorRepresentativeAt.value {G : LiftedVectorFunction Tag d q}
    {lift : Tag} {y : ComplexSpace d} (r : VectorRepresentativeAt G lift y) : ComplexSpace q :=
  G.value r.representative y

def VectorRepresentativeAt.coordinate {G : LiftedVectorFunction Tag d q}
    {lift : Tag} {y : ComplexSpace d} (r : VectorRepresentativeAt G lift y) (i : Fin q) :
    RepresentativeAt (G.coordinate i) lift y :=
  ⟨r.representative, r.contains, r.same_lift⟩

@[simp] theorem VectorRepresentativeAt.coordinate_value {G : LiftedVectorFunction Tag d q}
    {lift : Tag} {y : ComplexSpace d} (r : VectorRepresentativeAt G lift y) (i : Fin q) :
    (r.coordinate i).value = r.value i := rfl

/-- A local comparison includes actual coverage of every source point. -/
structure LocalLiftedVectorInclusion (G H : LiftedVectorFunction Tag d q) where
  represented : ∀ r y, y ∈ G.domain r →
    ∃ (W : Set (ComplexSpace d)) (s : H.Representative),
      IsOpen W ∧ y ∈ W ∧ W ⊆ G.domain r ∧ W ⊆ H.domain s ∧
      H.tag s = G.tag r ∧ Set.EqOn (G.value r) (H.value s) W

/-- Joint graph identity supplies every scalar independent germ. -/
theorem LocalLiftedVectorInclusion.coordinate {G H : LiftedVectorFunction Tag d q}
    (I : LocalLiftedVectorInclusion G H) (i : Fin q) :
    LocalLiftedInclusion (G.coordinate i) (H.coordinate i) := {
  represented := by
    intro r y hy
    obtain ⟨W, s, hW, hyp, hG, hH, htag, heq⟩ := I.represented r y hy
    exact ⟨W, s, hW, hyp, hG, hH, htag, fun _ hz => congrFun (heq hz) i⟩ }

/-- The comparison transports a joint representative and its actual
germ, before any derivative, path or graph substitution. -/
theorem LocalLiftedVectorInclusion.sample {G H : LiftedVectorFunction Tag d q}
    (I : LocalLiftedVectorInclusion G H) {lift : Tag} {y : ComplexSpace d}
    (r : VectorRepresentativeAt G lift y) :
    ∃ s : VectorRepresentativeAt H lift y, r.value = s.value ∧
      G.value r.representative =ᶠ[𝓝 y] H.value s.representative := by
  obtain ⟨W, s, hW, hy, _, hdomain, htag, heq⟩ := I.represented r.representative y r.contains
  refine ⟨⟨s, hdomain hy, htag.trans r.same_lift⟩, heq hy, ?_⟩
  filter_upwards [hW.mem_nhds hy] with z hz
  exact heq hz

#print axioms LiftedVectorFunction.coordinate
#print axioms VectorRepresentativeAt.coordinate
#print axioms VectorRepresentativeAt.coordinate_value
#print axioms LocalLiftedVectorInclusion.coordinate
#print axioms LocalLiftedVectorInclusion.sample

end Hilbert16.Blueprint
