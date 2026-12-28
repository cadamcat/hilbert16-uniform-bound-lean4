import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerBounds
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchJetDrop
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.GuardedInnerExtensions
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual uniform inner boxes of lower jet order -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

def innerScalingSlope (s : Space (a + 1) → ℝ) (q : Space (a + 1)) : ℝ :=
  q (Fin.last a) * clockDerivative s q / s q

namespace RegularCriticalBranch

/-- Uniform constants fixed before the physical restriction give an
actual box of lower order, with the original field identity and a common
larger analytic disk. Source: 09-subdivision.tex:487–510. -/
theorem exists_smallSlopeInnerBox (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ))),
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ 0 < C.radius q ∧
            (K⁻¹ * s q ≤ C.radius q ∧ C.radius q ≤ K * s q) ∧
            |innerScalingSlope s q / C.innerLeading q 1 (s q)| ≤ α ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D),
          Q.order = n ∧ Q.radius = H ∧
            Q.extension = C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H := by
  obtain ⟨c, δ₀, α, hc, hδ₀, hα, hdrop⟩ := C.small_slope_inner_jet_drop hn hK hH
  let δ := min δ₀ (B.radius / (4 * H))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos B.radius_positive (by positivity))
  let M := C.innerUpperConstant K H δ α
  have hM : 0 < M := C.innerUpperConstant_positive (by linarith) hH hδ.le hα.le
  refine ⟨δ, α, hδ, hα, ?_⟩
  intro s D hdata
  let R := stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D
  let F := C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H
  have hbase {x : Space (a + 2)} (hx : x ∈ D.region) :
      clockBasePoint P x ∈ C.center.base := (D.subset hx).2.1
  have hroom {x : Space (a + 2)} (hx : x ∈ D.region) :
      s (clockBasePoint P x) * (2 * H) ≤ B.radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp
      ((hdata x hx).2.1.trans (min_le_right _ _))
    nlinarith
  have hvalid {x : Space (a + 2)} (hx : x ∈ D.region) :
      C.innerClockValid s H (Fin.snoc (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1) := by
    change C.innerClockValid s H (Fin.snoc (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1)
    rw [← clockBasePoint_eq]
    exact ⟨hbase hx, (hdata x hx).1, hroom hx⟩
  refine ⟨{
    order := n
    radius := H
    constant := M / (c / 2)
    radius_positive := hH
    constant_positive := div_pos hM (half_pos hc)
    scale := fun p τ => (c / 2) * |C.innerLeading (Fin.snoc p τ) 1 (s (Fin.snoc p τ))|
    scale_positive := ?_
    extension := F
    analytic := C.guardedInnerExtension_analytic s (fun _ => 1) (innerScalingSlope s) hH
    actual := ?_
    estimates := ?_ }, rfl, rfl, rfl⟩
  · intro x hx
    have hs := (hdata x hx).1
    have hL := C.innerLeading_ne_zero (hbase hx) one_ne_zero (ne_of_gt hs)
    apply mul_pos (half_pos hc)
    rw [← clockBasePoint_eq]
    exact abs_pos.mpr hL
  · intro x hx
    change C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H _ _ _ = _
    rw [C.guardedInnerExtension_eq s (fun _ => 1) (innerScalingSlope s) (hvalid hx)]
    have hactual := C.innerExtension_actual (fun p τ => s (Fin.snoc p τ)) D hx
    have hclock : (R.coordinate x).1 = (P.coordinate x).1 := rfl
    simpa only [hclock, innerScalingSlope, clockDerivative, clockBasePoint_eq, Fin.init_snoc,
      Fin.snoc_last] using hactual
  · intro x hx
    obtain ⟨hs, hsδ, hpos, hcompare, hslope, hstate⟩ := hdata x hx
    have heq := C.guardedInnerExtension_eq s (fun _ => 1) (innerScalingSlope s) (hvalid hx)
    have hq : Fin.snoc (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1 = clockBasePoint P x := by
      rw [clockBasePoint_eq]
      rfl
    refine ⟨hstate, ?_, ?_⟩
    · intro z hz
      change ‖C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H _ _ z‖ ≤ _
      rw [heq, hq]
      have hbound := C.innerExtension_norm_le (hbase hx) hK hH hα.le hs hsδ
        (hroom hx) hcompare.2 one_ne_zero hslope hz
      apply hbound.trans_eq
      change |C.innerLeading (clockBasePoint P x) 1 (s (clockBasePoint P x))| * M =
        M / (c / 2) * ((c / 2) * |C.innerLeading _ 1 (s _)|)
      field_simp [ne_of_gt hc]
      <;> ring
    · change (c / 2) * |C.innerLeading _ 1 (s _)| ≤
        ∑ j ∈ Finset.range (n + 1), ‖iteratedDeriv j (F _ _) _‖
      dsimp only [F]
      rw [heq, hq]
      exact hdrop _ (hbase hx) _ hs (hsδ.trans (min_le_left _ _)) hpos hcompare
        1 (innerScalingSlope s (clockBasePoint P x)) one_ne_zero hslope _ (abs_le.mp hstate.le)

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_smallSlopeInnerBox

end Hilbert16.ScalarSubdivision
