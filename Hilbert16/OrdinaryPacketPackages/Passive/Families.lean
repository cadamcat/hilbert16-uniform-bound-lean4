import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
/-!
# Extended controlled families of the passive extension

An old controlled family of an old working request is extended member by
member (`passiveExtendTest`) to a controlled family of the new working request:
the paths, geometries, thresholds and background controls are the old ones;
the common bound and the small-jet modulus are enlarged to cover the jets of
the extended ordinary tests. The new ordinary tests supply their own strip from
the unchanged angular start, contain the unchanged rooms in their width and
supply the raw growth of their derivatives and the vertical drift of their values on those rooms. Every consumer (anchor families with passive
paths, path states, response families) proves the hypotheses for its own
ordinary tests.
Source: 04-calculus.tex:46–77 (common bounds and moduli of a controlled
family), 1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {m n q k : ℕ} {F : FlagSignature m k}

/-- Move each working anchor to the later of its old position and the sample,
cutting the rooms at the corresponding backstep. The original path, ordinary
test and constants are retained. Source: 03-separation.tex:106–112, 04-calculus.tex:46–77. -/
def passiveSampleBase {b : Space n} {W : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b W ι) (sample : ι → ℝ) : ControlledPacketTests F b W ι :=
  let anchor i := max (B.test i).workingAnchor (sample i)
  have later (i : ι) : (B.test i).workingAnchor ≤ anchor i := le_max_left _ _
  let tests := fun i => (B.test i).reanchor (anchor i) (later i)
  have cut (i : ι) : (B.test i).workingAnchor - W.backstep ≤ (tests i).workingAnchor - W.backstep :=
    sub_le_sub_right (later i) _
  have sub : ∀ i sign j, ((tests i).geometry.room sign j).domain ⊆
      ((B.test i).geometry.room sign j).domain :=
    fun i _ _ _ hz => (B.test i).reanchor_domain_subset _ (later i) hz
  { B with
    test := tests
    ordinary_forward_strip := fun i z hz hf hw =>
      B.ordinary_forward_strip i z (((B.test i).commonStart_le_cut (later i)).trans_lt hz)
        ((cut i).trans hf) hw
    ordinary_room_width := fun i sign j z hz => B.ordinary_room_width i sign j z (sub i sign j hz)
    start_floor := fun i sign j hj => by
      have old := B.start_floor i sign j hj
      rw [(B.test i).geometry.common_start, (B.test i).geometry_backstep] at old
      exact old.trans (cut i)
    cap_control := B.cap_control.reindex id (fun _ => rfl) cut
    ordinary_jet_bound := fun i j a ha u hu hf => B.ordinary_jet_bound i j a ha u hu ((cut i).trans hf)
    positive_jet_small := fun L i j a ha hm u hu hf =>
      B.positive_jet_small L i j a ha hm u hu ((cut i).trans hf)
    background_domain := fun i sign j l z hz =>
      B.background_domain i sign j l ⟨sub i sign j hz.1, (cut i).trans hz.2⟩
    background_value := fun i sign j l => (B.background_value i sign j l).mono (sub i sign j)
    geometry_error_bound := fun i u hf => B.geometry_error_bound i u ((cut i).trans hf)
    ordinary_room_growth := let ⟨K, hK⟩ := B.ordinary_room_growth
      ⟨K, fun i sign j z hz hf hr => hK i sign j z (sub i sign j hz) ((cut i).trans hf) hr⟩
    ordinary_room_drift := let ⟨K, hK⟩ := B.ordinary_room_drift
      ⟨K, fun i sign j z hz hf hi => hK i sign j z (sub i sign j hz) ((cut i).trans hf) hi⟩
    ordinary_derivative_taylor := B.ordinary_derivative_taylor.restrict id
      (fun _ => rfl) (fun _ => rfl) sub le_rfl }

theorem passiveSampleBase_domain {b : Space n} {W : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b W ι) (sample : ι → ℝ) (i : ι) (sign : Bool) (j : Fin m) :
    (((passiveSampleBase B sample).test i).geometry.room sign j).domain =
      ((B.test i).geometry.room sign j).domain ∩
        {z | max (B.test i).workingAnchor (sample i) - W.backstep < z.re} :=
  (B.test i).reanchor_domain _ (le_max_left _ _) sign j

/-- Extend an old controlled family member by member. -/
def passiveExtendControlled {b : Space n} {r : Space q} {W : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b W ι) (R : PacketRequest m (n + q) k (Fin.append b r))
    (O : ι → OrdinaryTest (n + q) (Fin.append b r) W.jetOrder) (wa : ι → ℝ)
    (hwa : ∀ i, (B.test i).workingAnchor = wa i)
    (hrange : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      z ∈ (O i).domain ∧ (O i).value z ∈ (passiveWorkingRequest r R W).ordinary.larger)
    (hstart : ∀ i, (O i).start ≤ wa i - W.backstep)
    (hstrip : ∀ i (z : ℂ), (B.test i).geometry.commonStart < z.re →
      |z.im| < (O i).halfWidth → z ∈ (O i).domain)
    (hwidth : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      |z.im| < (O i).halfWidth)
    (K : ℝ) (hK : B.commonBound ≤ K) (V : ℝ → VanishingModulus)
    (hV : ∀ L u, (B.smallJets L).value u ≤ (V L).value u)
    (hjet : ∀ i j a, a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (O i).domain →
      (B.test i).workingAnchor - W.backstep ≤ u →
      ‖realJet a (fun v => ((O i).real_reference v j : ℂ)) u‖ ≤ K)
    (hsmall : ∀ (L : ℝ) i j a, 0 < a → a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (O i).domain →
      (B.test i).workingAnchor - W.backstep ≤ u → |u - (B.test i).path.anchor| ≤ L →
      ‖realJet a (fun v => ((O i).real_reference v j : ℂ)) u‖ ≤ (V L).value u)
    (hreturn : ∀ U : Set (Space (n + q)), IsOpen U → Fin.append b r ∈ U →
      ∀ i, ∃ start : ℝ, ∀ u, start ≤ u → (O i).real_reference u ∈ U)
    (hgrowth : OrdinaryRoomGrowth
      (fun i => passiveExtendTest (B.test i) R (O i) (wa i) (hwa i) (hrange i) (hstart i))
      B.threshold)
    (hdrift : OrdinaryRoomDrift
      (fun i => passiveExtendTest (B.test i) R (O i) (wa i) (hwa i) (hrange i) (hstart i)))
    (ordinaryTaylor : OrdinaryDerivativeTaylor O
      (fun i sign j => ((B.test i).geometry.room sign j).domain) W.taylorOrder) :
    ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι where
  test i := passiveExtendTest (B.test i) R (O i) (wa i) (hwa i) (hrange i) (hstart i)
  ordinary_forward_strip := fun i z hz _ => hstrip i z hz
  ordinary_room_width := hwidth
  anchorFloor := B.anchorFloor
  anchor_floor := B.anchor_floor
  startFloor := B.startFloor
  start_floor := B.start_floor
  polylogBound := B.polylogBound
  polylog_bound := B.polylog_bound
  bufferBound := B.bufferBound
  buffer_bound := B.buffer_bound
  free_rules := B.free_rules
  cap_control := B.cap_control.reindex id (fun _ => rfl) (fun i => sub_le_sub_right (hwa i).le _)
  commonBound := K
  commonBound_positive := B.commonBound_positive.trans_le hK
  smallJets := V
  threshold := B.threshold
  logarithm_comparisons := B.logarithm_comparisons
  speed_comparisons := B.speed_comparisons
  gap_comparisons := B.gap_comparisons
  speed_gap_comparisons := B.speed_gap_comparisons
  comparisons_diverge := B.comparisons_diverge
  ordinary_jet_bound := fun i j a ha u hu hf =>
    hjet i j a ha u hu ((sub_le_sub_right (hwa i).le W.backstep).trans hf)
  positive_jet_small := fun L i j a ha ho u hu hf =>
    hsmall L i j a ha ho u hu ((sub_le_sub_right (hwa i).le W.backstep).trans hf)
  backgroundControl := B.backgroundControl
  background_domain := fun i sign j l z hz =>
    B.background_domain i sign j l ⟨hz.1, (B.test i).cut_le_re_of_mem_room hz.1⟩
  background_value := B.background_value
  background_reference := B.background_reference
  background_bound i sign j l := (B.background_bound i sign j l).trans hK
  geometry_bound i := (B.geometry_bound i).trans hK
  geometry_error := B.geometry_error
  geometry_error_bound := fun i u hf =>
    B.geometry_error_bound i u ((sub_le_sub_right (hwa i).le W.backstep).trans hf)
  individual_return := hreturn
  ordinary_room_growth := hgrowth
  ordinary_room_drift := hdrift
  ordinary_derivative_taylor := ordinaryTaylor

end Hilbert16.OrdinaryPacketPackages
