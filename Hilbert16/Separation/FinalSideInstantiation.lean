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
import Hilbert16.Separation.FinalGraphs
import Hilbert16.Separation.FinalNarrowing
import Hilbert16.Separation.FinalRoomWidths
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
The actual final corrected zero sides instantiate complete angular
narrowings. Their common error modulus and quantitative margins prepare
all controls without changing the selected corrections or real cuts.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Actual final zero graphs, their uniform raw error and polynomial
good-to-zero margins produce a complete narrowing of the original
geometry, retaining its raw determinations and every inner join. -/
theorem exists_final_side_narrowing (Q : CoupledQuantitativeControl G)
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
      (∀ u, N.geometry.error.value u = (A.test i).geometry.error.value u + rawError.value u) := by
  classical
  let old := (A.test i).geometry
  have hp : p = (A.test i).path.smallestNode := by
    apply Fin.ext
    have h := (A.test i).path.smallest_last
    omega
  let clipped := rootClippedGeometry old
  let base := tailAngularGeometry clipped start hstart.le
  obtain ⟨constant, _, hconstant, hwidth⟩ := exists_final_inwardRoom_width_bounds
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
  refine ⟨N, rfl, ?_, ?_, ?_, rfl, rfl, fun _ => rfl⟩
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

#print axioms Hilbert16.Separation.exists_final_side_narrowing
