import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
/-!
# Actual terminal background child jets on a compact coefficient room

Source: 04-calculus.tex:46–49,101–109,141–158,291–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem label_eq_leaf (α : PacketLabel m) (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

private theorem background_jet_of_label_eq {X : PacketRequest m n k b}
    {T : PacketTest F n b X} (E : PacketEvaluation C T)
    (l : Fin m) (sign : Bool) {α β : PacketLabel m} (h : α = β)
    {z : ℂ} (hz : z ∈ E.backgroundRawDomain l sign β)
    (r : RepresentativeAt ((C.backgroundAtlas l).raw sign β)
      (E.backgroundRaw l sign β).lift (T.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.backgroundRaw l sign α).jet word z =
      complexIndependentJet word
        (((C.backgroundAtlas l).raw sign β).value r.representative) (T.input z) := by
  subst h
  exact evaluation_jet_at_representative (E.backgroundRaw l sign α) hz r word

/-- At a terminal label the actual background raw jets are the ordinary coefficient jets. -/
theorem frameBackgroundRaw_terminal_jet {X : PacketRequest m n k b}
    {T : PacketTest F n b X} (E : PacketEvaluation C T)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (h : α.1.val = m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ E.backgroundRawDomain l sign α)
    (hord : ordinaryProjection (T.input z) ∈
      ((C.backgroundAtlas l).coefficient sign (castLeaf α h)).domain) :
    (E.backgroundRaw l sign α).jet word z = complexIndependentJet word
      (fun y => ((C.backgroundAtlas l).coefficient sign (castLeaf α h)).value
        (ordinaryProjection y)) (T.input z) := by
  let ν := castLeaf α h
  have hleaf : α = PacketLabel.leaf m ν := label_eq_leaf α h
  have hzleaf : z ∈ E.backgroundRawDomain l sign (PacketLabel.leaf m ν) := hleaf ▸ hz
  obtain ⟨r⟩ := (E.backgroundRaw l sign (PacketLabel.leaf m ν)).sample_representative hzleaf
  have hjet := background_jet_of_label_eq E l sign hleaf hzleaf r word
  have hev : (fun y => ((C.backgroundAtlas l).coefficient sign ν).value
      (ordinaryProjection y)) =ᶠ[nhds (T.input z)]
      ((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).value r.representative := by
    filter_upwards [
      (((C.backgroundAtlas l).raw sign (PacketLabel.leaf m ν)).domain_open
        r.representative).mem_nhds r.contains,
      (((ordinaryLifted Unit k ((C.backgroundAtlas l).coefficient sign ν)).domain_open
        ()).mem_nhds hord)] with y hyr hyc
    exact ((C.backgroundAtlas l).terminal_identity sign ν r.representative y hyr hyc).symm
  exact hjet.trans ((complexIndependentJet_eventuallyEq hev word).self_of_nhds).symm

variable (R X : PacketRequest m n k b)
  (hprep : (frameBackgroundSourceRequest C R).Refines X)
  {ι : Type} (T : ControlledPacketTests F b X ι)
  (E : ∀ i, PacketEvaluation C (T.test i))

include hprep in
/-- Every actual terminal canonical background child jet has one uniform finite bound
on its own domain. Source: 04-calculus.tex:95–109,288–313. -/
theorem frameBackgroundTerminalChildren_bounded :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → ∀ (hlast : j.val + 1 = m) a,
          a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms →
          ∀ i (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
            ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              z ∈ (E i).backgroundRawDomain l sign (PacketLabel.child j 0 a) →
              ‖((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet word z‖ ≤ D := by
  classical
  let Leaves := frameBackgroundTerminalLeaves C R
  obtain ⟨K, hK, hroom, hKleaf⟩ := frameBackgroundSourceRequest_terminal_compact C R
  have hXK : ∀ w ∈ X.ordinary.larger, w ∈ K := fun _ hw =>
    hroom (hprep.2.2.2.2.2.2.2.2.2.2.2.2.1 hw)
  have hLeafDomain : ∀ x : Fin m × Bool × Space m, x ∈ Leaves →
      K ⊆ ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain := by
    intro x hx
    dsimp only [Leaves, frameBackgroundTerminalLeaves] at hx
    obtain ⟨l, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨sign, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    by_cases hlast : j.val + 1 = m
    · rw [dite_eq_left hlast] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hKleaf l sign j t ht hlast a (Finset.mem_toList.mp ha)
    · rw [dite_eq_right hlast] at hx
      cases hx
  let f : ((Fin m × Bool × Space m) × List (ComplexDerivativeSlot (n + k))) → ℝ :=
    fun x => if hx : x.1 ∈ Leaves.toFinset then
      max 1 (ordinaryCoefficient_jet_bounded
        ((C.backgroundAtlas x.1.1).coefficient x.1.2.1 x.1.2.2)
        hK (hLeafDomain x.1 (List.mem_toFinset.mp hx)) x.2).choose
    else 1
  have hf1 : ∀ x, 1 ≤ f x := by
    intro x
    dsimp only [f]
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hfnn : ∀ x, 0 ≤ f x := fun x => zero_le_one.trans (hf1 x)
  let Index := Leaves.toFinset ×ˢ R.derivatives
  let D : ℝ := 1 + ∑ x ∈ Index, f x
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hfnn x)
  refine ⟨D, hD, ?_⟩
  intro l sign j t ht hlast a ha i word hw z hz inside
  let leaf : Fin m × Bool × Space m :=
    (l, sign, castLeaf (PacketLabel.child j 0 a) hlast)
  have hleaf : leaf ∈ Leaves := frameBackgroundTerminalLeaves_mem C R l sign j t ht hlast a ha
  have hleafFin : leaf ∈ Leaves.toFinset := List.mem_toFinset.mpr hleaf
  have hordK : (T.test i).ordinary.value z ∈ K :=
    hXK _ ((T.test i).room_ordinary_range hz.1).2
  have hproj := ordinaryProjection_test_input (T.test i) z
  have hord : ordinaryProjection ((T.test i).input z) ∈ K := by rw [hproj]; exact hordK
  let coefficient := (C.backgroundAtlas l).coefficient sign
    (castLeaf (PacketLabel.child j 0 a) hlast)
  have hbound := (ordinaryCoefficient_jet_bounded coefficient hK
    (hLeafDomain leaf hleaf) word).choose_spec ((T.test i).input z) hord
  rw [frameBackgroundRaw_terminal_jet (E i) l sign (PacketLabel.child j 0 a) hlast word
    inside
    (hLeafDomain leaf hleaf hord)]
  have hfx : f (leaf, word) = max 1
      (ordinaryCoefficient_jet_bounded coefficient hK (hLeafDomain leaf hleaf) word).choose := by
    dsimp only [f]
    rw [dite_eq_left hleafFin]
  have hsum : f (leaf, word) ≤ ∑ x ∈ Index, f x :=
    Finset.single_le_sum (fun x _ => hfnn x) (Finset.mem_product.mpr ⟨hleafFin, hw⟩)
  calc
    _ ≤ (ordinaryCoefficient_jet_bounded coefficient hK
      (hLeafDomain leaf hleaf) word).choose := hbound
    _ ≤ max 1 (ordinaryCoefficient_jet_bounded coefficient hK
      (hLeafDomain leaf hleaf) word).choose := le_max_right _ _
    _ = f (leaf, word) := hfx.symm
    _ ≤ ∑ x ∈ Index, f x := hsum
    _ ≤ D := le_add_of_nonneg_left zero_le_one

end Hilbert16.FramePolynomial
