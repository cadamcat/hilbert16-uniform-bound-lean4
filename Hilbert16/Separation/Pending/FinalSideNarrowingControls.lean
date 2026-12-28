import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.AngularControls
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalNarrowing
import Hilbert16.Separation.FinalRoomWidths
import Hilbert16.Separation.FinalSideInstantiation
import Hilbert16.Separation.FinalTerminal
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBandPositivity
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.InwardRooms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TailNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
# The final side narrowing with its constant, polylogarithmic and buffer powers

`exists_final_side_narrowing` with three more conclusions: the narrowed geometry's constant is the
final width constant `max constant (max (4D) (4D/ε_p))` with `D = 8 e²`, its polylogarithmic power is
the original one and its buffer power is the original one plus one. The uniform chain needs them to
bound the narrowings of a proxy family in common (Separation/ProxyNarrowingControls.lean).
Source: 03-separation.tex:413–433,1336–1427 (1358–1360).
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- At the final level, the universal good-to-side gap gives the angular
collar and side-width bounds with a single constant chosen before either
sign or any point of the real ray, whose explicit value matches the final max. -/
private theorem exists_final_inwardRoom_width_bounds_controls {P : FreePath F}
    (geometry : AngularGeometry P) (hp : p = P.smallestNode) (start : ℝ)
    (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (8 * Real.exp 2 * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u) :
    let rooms := fun sign => inwardRoom (geometry.room sign p) start (side sign)
      (by rw [geometry.common_start]; exact hstart) (hcontinuous sign) (hside sign)
    ∃ C' : ℝ, 0 < C' ∧ geometry.constant ≤ C' ∧
      C' = max geometry.constant (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / geometry.epsilon p)) ∧
      ∀ sign u, start < u →
      geometry.epsilon p / (C' * (P.rate p u) ^ 2) ≤ (rooms sign).collarWidth u ∧
      1 / (C' * P.rate p u * (1 + P.referenceLog p u) ^ (geometry.bufferPower + 1)) ≤
        (rooms sign).sideWidth u := by
  let D : ℝ := 8 * Real.exp 2
  let C' := max geometry.constant (max (4 * D) (4 * D / geometry.epsilon p))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : geometry.constant ≤ C' := le_max_left _ _
  have hCpos : 0 < C' := geometry.constant_positive.trans_le hC
  have hDC : 4 * D ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hDCepsilon : 4 * D ≤ C' * geometry.epsilon p := by
    apply (div_le_iff₀ (geometry.epsilon_positive p)).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', hCpos, hC, rfl, ?_⟩
  intro sign u hu
  have hroom : (geometry.room sign p).start < u := by
    rw [geometry.common_start]
    exact hstart.trans_lt hu
  have hpath : P.start < u := geometry.path_start.trans_lt (hstart.trans_lt hu)
  have hrate := geometry.rates_positive sign p u hroom
  have hrateRef : P.rate p u = P.referenceLog p u := by
    rw [hp]
    exact smallest_rate_eq_referenceLog P hpath
  have hroomStart : (geometry.room sign p).start ≤ start := by
    rw [geometry.common_start]
    exact hstart
  have hsideOld : 1 / (geometry.constant * P.rate p u * (1 + P.rate p u) ^ geometry.bufferPower) ≤
      (geometry.room sign p).sideWidth u := by
    simpa only [hrateRef] using geometry.side_width_lower sign p u hroom
  refine ⟨inwardRoom_collar_lower (hstart := hroomStart) (hcontinuous := hcontinuous sign)
    (hside := hside sign) (geometry.epsilon_positive p).le hrate geometry.constant_positive hD
    hC hDC (geometry.collar_width_lower sign p u hroom) (hgap sign u hu), ?_⟩
  simpa only [hrateRef] using inwardRoom_side_lower
    (hstart := hroomStart) (hcontinuous := hcontinuous sign) (hside := hside sign)
    (geometry.epsilon_positive p) hrate geometry.constant_positive hD hC hDCepsilon
    hsideOld (hgap sign u hu)

/-- Actual final zero graphs give a narrowing with the final width constant, the original
polylogarithmic power and the buffer power raised by one. Source: 03-separation.tex:413–433. -/
theorem exists_final_side_narrowing_controls (Q : CoupledQuantitativeControl G)
    (hlast : p.val + 1 = m) (i : ι) (cut start : ℝ) (bias : ℂ → ℂ)
    (rawError : VanishingModulus)
    (hstart : (A.test i).geometry.commonStart < start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start ≤ u →
      side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u))
    (hzero : ∀ sign u, start < u →
      (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0)
    (hgap : ∀ sign u, start < u →
      (A.test i).geometry.epsilon p /
          (8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
        side sign u - ((A.test i).geometry.room sign p).good u)
    (hraw : ∀ (sign : Bool) (z : ℂ), start < z.re → z ∈ ((A.test i).geometry.room sign p).domain →
      ‖terminalInwardBarrier G i sign cut (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower bias z -
        ((A.test i).geometry.determination sign p).barrier p
          (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤ rawError.value z.re)
    (hpositive : ∀ z ∈ {w : ℂ | start < w.re ∧ ∀ sign, signedHeight sign w < side sign w.re},
      0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower z).re) :
    ∃ N : AngularNarrowing (A.test i).geometry p,
      N.geometry.commonStart = start ∧
      (∀ sign j, (N.geometry.room sign j).domain =
        (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
      (∀ sign, (N.geometry.room sign p).side = side sign) ∧
      (∀ sign, N.geometry.sideDefining sign p = fun z =>
        scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
          (subtractiveLogLift (Complex.exp z) (bias z)) (A.test i).geometry.sidePower) ∧
      N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
      N.geometry.sidePower = (A.test i).geometry.sidePower ∧
      (∀ u, N.geometry.error.value u = (A.test i).geometry.error.value u + rawError.value u) ∧
      N.geometry.constant ≤ max (A.test i).geometry.constant
        (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)) ∧
      N.geometry.polylogPower = (A.test i).geometry.polylogPower ∧
      N.geometry.bufferPower = (A.test i).geometry.bufferPower + 1 := by
  classical
  let old := (A.test i).geometry
  have hp : p = (A.test i).path.smallestNode := by
    apply Fin.ext
    have h := (A.test i).path.smallest_last
    omega
  let clipped := rootClippedGeometry old
  let base := tailAngularGeometry clipped start hstart.le
  obtain ⟨constant, _, hconstant, hconstant_eq, hwidth⟩ :=
    exists_final_inwardRoom_width_bounds_controls
      clipped hp start hstart.le side hcontinuous (fun sign u hu => hside sign u hu.le) hgap
  let error : VanishingModulus :=
    { value := fun u => old.error.value u + rawError.value u
      nonnegative := fun u => add_nonneg (old.error.nonnegative u) (rawError.nonnegative u)
      tends_zero := by simpa only [add_zero] using old.error.tends_zero.add rawError.tends_zero }
  let prepared := enlargeAngularControls base constant hconstant (old.bufferPower + 1)
    (Nat.le_succ _) error (fun u => le_add_of_nonneg_right (rawError.nonnegative u))
  let defining : ℂ → ℂ := fun z =>
    scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
      (subtractiveLogLift (Complex.exp z) (bias z)) old.sidePower
  let hdata : FinalSideData prepared p :=
    { last := hlast
      side := side
      continuous_side := hcontinuous
      between := fun sign u hu => hside sign u hu.le
      defining := fun _ => defining
      zero := by
        intro sign u hu
        have hcommon : old.commonStart < u := hstart.trans hu
        have hroom : (old.room sign p).start < u := by rwa [old.common_start]
        have hgood := ((old.room sign p).collar_small u hroom).1
        have hbetween := hside sign u hu.le
        have hfull : atHeight sign u (side sign u) ∈ fullCoupledDomain clipped p := by
          refine ⟨sign, mem_rootClipped_coupledDomain_of_nonneg_below_outer_side old sign p
            (by simpa only [atHeight_re] using hcommon) ?_ ?_⟩
          · simpa only [signedHeight_atHeight] using (hgood.trans hbetween.1).le
          · simpa only [signedHeight_atHeight, atHeight_re] using hbetween.2
        have hmodel := inwardBiasedCoupledBarrier_smallest_eq_exp_model Q hp cut old.sideWeight
          old.sidePower bias hfull
        change (scalePowerBarrier _ _ old.sidePower).re = 0
        rw [← hmodel]
        exact hzero sign u hu
      approximation := by
        intro sign z hz
        have hlate : start < z.re := hz.1
        have hclip : z ∈ (rootClippedRoom old sign p).domain :=
          ⟨by change (old.room sign p).start < z.re
              rw [old.common_start]
              exact hstart.trans hlate, hz.2⟩
        have horiginal := rootClippedRoom_domain_subset old sign p hclip
        have hterminal := terminalInwardBarrier_smallest_eqOn Q hp sign cut old.sideWeight
          old.sidePower bias horiginal
        change ‖defining z - (old.determination sign p).barrier p old.sideWeight
          old.sidePower z‖ ≤ old.error.value z.re + rawError.value z.re
        rw [show defining z = terminalInwardBarrier G i sign cut old.sideWeight old.sidePower bias z
          from hterminal.symm]
        exact (hraw sign z hlate horiginal).trans
          (le_add_of_nonneg_left (old.error.nonnegative z.re))
      positive := by
        intro sign z hz hbelow
        have hlate : start < z.re := hz.1
        have hclip : z ∈ (rootClippedRoom old sign p).domain :=
          ⟨by change (old.room sign p).start < z.re
              rw [old.common_start]
              exact hstart.trans hlate, hz.2⟩
        exact (final_barriers_pos_below_side Q hp hstart.le side
          (fun s u hu => hside s u hu.le) hpositive hclip hlate hbelow).2
      collar_lower := fun sign u hu => (hwidth sign u hu).1
      side_width_lower := fun sign u hu => (hwidth sign u hu).2 }
  let N : AngularNarrowing old p :=
    { geometry := finalSideGeometry hdata
      domains := fun sign j z hz =>
        (rootClippedTailNarrowing old p start hstart.le).domains sign j hz
      logarithms := fun _ _ => rfl
      backgrounds := fun _ _ => rfl
      weight := le_rfl
      power := le_rfl
      inner_epsilon := fun _ _ => rfl
      inner_joins := fun _ _ _ _ _ _ => rfl
      inner_rooms := fun _ _ _ hj _ _ => ⟨if_neg (ne_of_lt hj), if_neg (ne_of_lt hj)⟩
      coupled_subset := fun sign z hz =>
        (rootClippedTailNarrowing old p start hstart.le).coupled_subset sign
          ((finalSideNarrowing hdata).coupled_subset sign hz) }
  refine ⟨N, rfl, ?_, ?_, ?_, rfl, rfl, fun _ => rfl, hconstant_eq.le, rfl, rfl⟩
  · intro sign j
    ext z
    constructor
    · intro hz
      exact ⟨⟨by change (old.room sign j).start < z.re
                 rw [old.common_start]
                 exact hstart.trans hz.1, hz.2⟩, hz.1⟩
    · rintro ⟨hz, hlate⟩
      exact ⟨hlate, hz.2⟩
  · intro sign
    funext u
    change (if p = p then side sign u else _) = side sign u
    simp only [ite_true]
  · intro sign
    change (if p = p then defining else _) = defining
    simp only [ite_true]

end Hilbert16.Separation
