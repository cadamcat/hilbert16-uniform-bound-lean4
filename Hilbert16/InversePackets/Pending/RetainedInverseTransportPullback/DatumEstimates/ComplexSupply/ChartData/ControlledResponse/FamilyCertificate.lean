import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.ChartCut
/-! # Retained data of a smaller response family -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}

/-- A smaller response family with the original ordinary tests and quantitative
chart-room boundaries. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure NarrowedResponse (rs : FlagPacketResponse B seed) where
  family : ControlledPacketTests F b R ι
  path : ∀ i, (family.test i).path = (rs.family.test i).path
  ordinary : ∀ i, (family.test i).ordinary = (B.test i).ordinary
  anchor_later : ∀ i, (B.test i).workingAnchor ≤ (family.test i).workingAnchor
  /-- The narrowed start is also no earlier than the response's own.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
  anchor_response : ∀ i, (rs.family.test i).workingAnchor ≤ (family.test i).workingAnchor
  start : ∀ i, (family.test i).geometry.commonStart =
    max (rs.family.test i).geometry.commonStart (B.test i).geometry.commonStart
  determination : ∀ i, HEq (family.test i).geometry.determination
    (rs.family.test i).geometry.determination
  sideDefining : ∀ i, (family.test i).geometry.sideDefining = (rs.family.test i).geometry.sideDefining
  sideWeight : ∀ i, (family.test i).geometry.sideWeight = (rs.family.test i).geometry.sideWeight
  sidePower : ∀ i, (family.test i).geometry.sidePower = (rs.family.test i).geometry.sidePower
  epsilon : ∀ i, (family.test i).geometry.epsilon = (rs.family.test i).geometry.epsilon
  constant : ∀ i, (family.test i).geometry.constant = (rs.family.test i).geometry.constant
  good : ∀ i sign j, ((family.test i).geometry.room sign j).good =
    ((rs.family.test i).geometry.room sign j).good
  side : ∀ i sign j, ((family.test i).geometry.room sign j).side =
    ((rs.family.test i).geometry.room sign j).side
  collarWidth : ∀ i sign j, ((family.test i).geometry.room sign j).collarWidth =
    ((rs.family.test i).geometry.room sign j).collarWidth
  domains : ∀ i sign j, ((family.test i).geometry.room sign j).domain ⊆
    ((rs.family.test i).geometry.room sign j).domain
  buffer : ∀ i, 6 ≤ (family.test i).geometry.bufferPower
  outer : ∀ i sign j u, (family.test i).geometry.commonStart < u →
    ((family.test i).geometry.room sign j).upper u ≤
      ((family.test i).geometry.room sign j).side u +
        2 * ((family.test i).geometry.room sign j).sideWidth u ∧
    ((family.test i).geometry.room sign j).sideWidth u ≤
      2 / ((family.test i).geometry.constant * (family.test i).path.rate j u *
        (1 + (family.test i).path.referenceLog j u) ^ (family.test i).geometry.bufferPower)
  lower : ∀ i sign (j : Fin m), j.val = 0 → ∀ u,
    (family.test i).geometry.commonStart < u →
      -(1 / (family.test i).path.rate j u) ≤ ((family.test i).geometry.room sign j).lower u
  threshold : family.threshold = rs.family.threshold

variable {rs : FlagPacketResponse B seed}

theorem sameInputs_input {T U : PacketTest F n b R} (h : T.SameInputs U) : T.input = U.input := by
  funext z
  unfold PacketTest.input
  rw [h.1, h.2.2.2.2.2]

theorem NarrowedResponse.input_eq (W : NarrowedResponse rs) (i : ι) :
    (W.family.test i).input = (rs.family.test i).input := by
  funext z
  unfold PacketTest.input
  rw [W.path i, W.ordinary i, (rs.same_inputs i).2.2.2.2.2]

theorem NarrowedResponse.collars (W : NarrowedResponse rs) (i : ι) (sign : Bool) (j : Fin m) :
    ((W.family.test i).geometry.room sign j).collar ⊆
      ((rs.family.test i).geometry.room sign j).collar := by
  intro z hz
  refine ⟨W.domains i sign j hz.1, ?_⟩
  simpa only [W.good i sign j, W.collarWidth i sign j] using hz.2

theorem NarrowedResponse.fringes (W : NarrowedResponse rs) (i : ι) (sign : Bool) (j : Fin m) :
    ((W.family.test i).geometry.room sign j).fringe ⊆
      ((rs.family.test i).geometry.room sign j).fringe := by
  intro z hz
  refine ⟨W.domains i sign j hz.1, ?_⟩
  simpa only [W.good i sign j, W.collarWidth i sign j, W.side i sign j] using hz.2

/-- The narrowed owner regions lie in the response's owner regions. -/
theorem NarrowedResponse.ownerRegion_subset (W : NarrowedResponse rs) (i : ι) (sign : Bool)
    (j : Fin m) (r : PacketRegion) :
    (W.family.test i).ownerRegion sign j r ⊆ (rs.family.test i).ownerRegion sign j r := by
  cases r
  · intro z hz
    change z ∈ ((W.family.test i).geometry.room sign j).belowSide at hz
    change z ∈ ((rs.family.test i).geometry.room sign j).belowSide
    refine ⟨W.domains i sign j hz.1, ?_⟩
    simpa only [W.side i sign j] using hz.2
  · exact W.collars i sign j
  · exact W.fringes i sign j

theorem determination_background {P Q : FreePath F} (hp : P = Q)
    {G : AngularGeometry P} {H : AngularGeometry Q} (hd : HEq G.determination H.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).background z l = (H.determination sign j).background z l := by
  subst hp
  exact congrArg (fun D : Bool → Fin m → BandDetermination P =>
    (D sign j).background z l) (eq_of_heq hd)

theorem determination_logarithm {P Q : FreePath F} (hp : P = Q)
    {G : AngularGeometry P} {H : AngularGeometry Q} (hd : HEq G.determination H.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).logarithm l z = (H.determination sign j).logarithm l z := by
  subst hp
  exact congrArg (fun D : Bool → Fin m → BandDetermination P =>
    (D sign j).logarithm l z) (eq_of_heq hd)

/-- The original Taylor constants serve the smaller forward regions.
Source: 03-separation.tex:91–100; 04-calculus.tex:46–57,780–786. -/
def NarrowedResponse.taylor (W : NarrowedResponse rs) {M : ℕ}
    (H : OrdinaryTaylorControl B M) : OrdinaryTaylorControl W.family M where
  constant := H.constant
  constant_positive := H.constant_positive
  smallJets := H.smallJets
  real_jet_bound := by
    intro i j a ha u hu hf
    rw [W.ordinary i] at hu ⊢
    exact H.real_jet_bound i j a ha u hu
      ((sub_le_sub_right (W.anchor_later i) _).trans hf)
  positive_jet_small := by
    intro L i j a hp ha u hu hf hL
    rw [W.ordinary i] at hu ⊢
    rw [W.path i, ← (rs.same_inputs i).2.2.2.2.1] at hL
    exact H.positive_jet_small L i j a hp ha u hu
      ((sub_le_sub_right (W.anchor_later i) _).trans hf) hL
  comparison := by
    intro i sign band j u v hz hf
    rw [W.ordinary i]
    exact H.comparison i sign band j u v
      (rs.domain_subset i sign band (W.domains i sign band hz))
      ((sub_le_sub_right (W.anchor_later i) _).trans hf)

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
