import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities3
/-!
# Retained join identities and bounds

Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The next piece on a parent collar point of the window is bounded by its raw packet growth.
Source: 03-separation.tex:91–112,270–294,1065–1116. -/
theorem parent_next_piece_norm_bound {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {j : Fin m} (hj : j < p) (sign : Bool)
    {z : ℂ} (hz : z ∈ (G.test.geometry.room sign j).collar)
    (hready : G.control.far.threshold.Ready G.test.path z.re)
    (hanchor : G.test.workingAnchor - G.request.backstep ≤ z.re) :
    let next : Fin m := ⟨j.val + 1, by omega⟩
    ‖((G.coupled.packet () sign).piece next
        (by change j.val + 1 ≤ p.val; have := hj; change j.val < p.val at this; omega)).jet [] z‖ ≤
      Real.exp ((G.coupled.bounds.constant + ∑ l, |ell l|) *
        ((G.test.geometry.determination sign next).scale next z).re +
        G.coupled.bounds.constant * G.test.path.enteringExceptional next) := by
  classical
  dsimp only
  let next : Fin m := ⟨j.val + 1, by omega⟩
  let geom := G.test.geometry
  let P := G.test.path
  let C₀ := G.coupled.bounds.constant
  let own : ℝ := ((geom.determination sign next).scale next z).re
  let coeff : Fin m → ℝ := fun l => if next ≤ l ∧ l < p then ell l else 0
  let w : ℂ := ∑ l : Fin m, (coeff l : ℂ) * (geom.determination sign next).scale l z
  let raw : ℂ := ((G.evaluation ()).raw sign
    ⟨next.castSucc, prefixCoefficients ell next⟩).jet [] z
  have hnextp : next ≤ p := by
    change j.val + 1 ≤ p.val
    have hj' : j.val < p.val := Fin.lt_def.mp hj
    omega
  have hParentNext := collar_inward_next geom (by
    change j.val + 1 < m
    have hj' : j.val < p.val := Fin.lt_def.mp hj
    omega) hz
  have hzNext : z ∈ (geom.room sign next).domain := by simpa [next] using hParentNext.1
  have hsideNext : signedHeight sign z ≤ (geom.room sign next).side z.re :=
    hParentNext.2.2.le
  have hownNonneg : 0 ≤ own := by
    have hstart : (geom.room sign next).start < z.re := hzNext.1
    have href : 1 < P.referenceLog next z.re :=
      geom.reference_positive sign next next z.re hstart
    have hden : 0 < (1 + P.referenceLog next z.re) ^ geom.bufferPower := by positivity
    have hlow : 0 < P.scale next z.re /
        (1 + P.referenceLog next z.re) ^ geom.bufferPower :=
      div_pos (Real.exp_pos _) hden
    exact le_of_lt (lt_of_lt_of_le hlow
      (geom.retained_buffer sign next next z le_rfl hzNext))
  have hscaleNonneg : ∀ l : Fin m, next ≤ l →
      0 ≤ ((geom.determination sign next).scale l z).re := by
    intro l hle
    have hstart : (geom.room sign next).start < z.re := hzNext.1
    have href : 1 < P.referenceLog l z.re :=
      geom.reference_positive sign next l z.re hstart
    have hden : 0 < (1 + P.referenceLog l z.re) ^ geom.bufferPower := by positivity
    have hlow : 0 < P.scale l z.re /
        (1 + P.referenceLog l z.re) ^ geom.bufferPower :=
      div_pos (Real.exp_pos _) hden
    exact le_of_lt (lt_of_lt_of_le hlow (geom.retained_buffer sign next l z hle hzNext))
  have hsumLaterNonneg :
      0 ≤ ∑ l ∈ Finset.univ.filter (next < ·),
        ((geom.determination sign next).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    exact hscaleNonneg l (le_of_lt (Finset.mem_filter.mp hl).2)
  have hinward := geom.inward_buffer sign next z hzNext hsideNext
  have hsideWeight : 1 ≤ geom.sideWeight := by linarith [geom.sideWeight_large]
  have hsumLater : (∑ l ∈ Finset.univ.filter (next < ·),
      ((geom.determination sign next).scale l z).re) ≤ own := by
    have hstart : (geom.room sign next).start < z.re := hzNext.1
    have href : 1 < P.referenceLog next z.re :=
      geom.reference_positive sign next next z.re hstart
    have hden : 0 < geom.constant *
        Real.rpow (P.referenceLog next z.re) (geom.sidePower + 1) := by
      apply mul_pos geom.constant_positive
      exact Real.rpow_pos_of_pos (by linarith) _
    have hbase : 0 ≤ P.scale next z.re /
        (geom.constant * Real.rpow (P.referenceLog next z.re)
          (geom.sidePower + 1)) := div_nonneg (Real.exp_pos _).le hden.le
    have hmul :
        geom.sideWeight *
          (∑ l ∈ Finset.univ.filter (next < ·),
            ((geom.determination sign next).scale l z).re) ≤ own := by
      dsimp [own]
      linarith
    have hle := mul_le_mul_of_nonneg_right hsideWeight hsumLaterNonneg
    nlinarith
  have hscaleLeOwn : ∀ l : Fin m, next ≤ l →
      ((geom.determination sign next).scale l z).re ≤ own := by
    intro l hle
    by_cases heq : l = next
    · subst l
      exact le_rfl
    · have hlt : next < l := lt_of_le_of_ne hle (Ne.symm heq)
      have hmem : l ∈ Finset.univ.filter (next < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsingle : ((geom.determination sign next).scale l z).re ≤
          ∑ i ∈ Finset.univ.filter (next < ·),
            ((geom.determination sign next).scale i z).re :=
        Finset.single_le_sum (fun i hi =>
          hscaleNonneg i (le_of_lt (Finset.mem_filter.mp hi).2)) hmem
      exact hsingle.trans hsumLater
  have hwr : w.re = ∑ l : Fin m, coeff l *
      ((geom.determination sign next).scale l z).re := by
    simp [w, Complex.mul_re]
  have hterm : ∀ l : Fin m,
      coeff l * ((geom.determination sign next).scale l z).re ≤
        |ell l| * own := by
    intro l
    by_cases hc : next ≤ l ∧ l < p
    · have hs := hscaleLeOwn l hc.1
      have hsn := hscaleNonneg l hc.1
      simp [coeff, hc]
      calc
        ell l * ((geom.determination sign next).scale l z).re
            ≤ |ell l| * ((geom.determination sign next).scale l z).re :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hsn
        _ ≤ |ell l| * own :=
            mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    · simp [coeff, hc]
      positivity
  have hw : w.re ≤ (∑ l : Fin m, |ell l|) * own := by
    rw [hwr]
    calc
      _ ≤ ∑ l : Fin m, |ell l| * own := Finset.sum_le_sum fun l _ => hterm l
      _ = (∑ l : Fin m, |ell l|) * own := (Finset.sum_mul _ _ _).symm
  have hrawLabel :
      (sign, ⟨next.castSucc, prefixCoefficients ell next⟩) ∈ G.request.labels :=
    G.control.raw_labels sign next hnextp
  have hbelow : z ∈ (geom.room sign next).belowSide :=
    ⟨hzNext, hsideNext⟩
  have hwin : G.test.InWindow G.coupled.bounds.threshold z.re :=
    ⟨hanchor, G.control.far.packet_ready () z.re hready⟩
  have hrawBound := G.coupled.bounds.raw_growth () sign next
    (prefixCoefficients ell next) [] G.control.zeroth z
    ⟨⟨hbelow, hwin⟩, Or.inl ⟨next, _, rfl, hrawLabel, hbelow⟩⟩
  have hdom : z ∈ (G.evaluation ()).domain sign ⟨next.castSucc, prefixCoefficients ell next⟩ :=
    (G.coupled.bounds.coverage () z hwin).1 sign _ (Or.inl ⟨next, _, rfl, hrawLabel, hbelow⟩)
  have hrawNorm : ‖raw‖ ≤ Real.exp (C₀ * own +
      C₀ * P.enteringExceptional next) := by
    dsimp [raw, C₀, own]
    exact norm_le_exp_of_logPlusNorm_le hrawBound
  have hpiece := coupled_formula_jet_nil (G.evaluation ()) sign next p ell
    ((G.coupled.packet () sign).piece next hnextp) Set.inter_subset_left ⟨hzNext, hdom⟩
  have hformula :
      ((G.coupled.packet () sign).piece next hnextp).jet [] z =
        raw * Complex.exp w := by
    simpa [raw, w, coeff, coupledFormula] using hpiece
  calc
    ‖((G.coupled.packet () sign).piece next hnextp).jet [] z‖ =
        ‖raw * Complex.exp w‖ := congrArg norm hformula
    _ = ‖raw‖ * Real.exp w.re := by rw [norm_mul, Complex.norm_exp]
    _ ≤ Real.exp (C₀ * own + C₀ * P.enteringExceptional next) *
        Real.exp ((∑ l : Fin m, |ell l|) * own) :=
      mul_le_mul hrawNorm (Real.exp_le_exp.mpr hw)
        (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((C₀ + ∑ l : Fin m, |ell l|) * own +
        C₀ * P.enteringExceptional next) := by
      rw [← Real.exp_add]
      congr 1
      ring


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
