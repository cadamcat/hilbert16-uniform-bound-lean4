import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.PathHorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.AdjacentSpeedEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.AngularGapEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.AngularImaginaryEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.AngularRealEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.AngularSpeedEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.DivergesEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.EstimateTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.ExceptionalEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.ExceptionalSpeedEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.FirstBoundsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.FreeJetsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.GapDivergesEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.GapJetsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.GapsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.JetsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.PositiveEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RateDivergesEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RateOrderEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.SecondSmallEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.VerticalGapJetsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.VerticalJetsEstimate
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.VerticalRealSpeedEstimate
/-! Estimates on each forward path, with a separate start for each member.
Source: 02-flags.tex:366–407,409–553,793–835. -/
noncomputable section
namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
open Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
open Set Filter
open scoped Topology
variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]
set_option maxHeartbeats 4000000 in
theorem path_estimates (hA : Saturated A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) (hSJ : S ≤ J) {N : ℕ}
    (hNS : N ≤ S) (q : ℕ) : ∃ S' : ℝ, startOf V q ≤ S' ∧ Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S') := by
  classical
  have hall : ∀ i, Good V S i := good_all hA (by omega) hSJ
  have hc : ∀ i, CGood V S i := cgood_all hA hJ hS2 hSJ
  have hW4 : 4 ≤ V.width := V.width_large
  have hf1 : ∀ i, Tail (startOf V) (fun q u => 1 ≤ pathLog V q i u) := fun i =>
    ((hall i).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)).mono
      fun q u _ ⟨h1, h2⟩ => (Real.one_le_exp h2.le).trans h1
  obtain ⟨KJ, PJ, hKJ, h₁⟩ := Tail.uniform (s := startOf V)
    (p := fun i K P q u => 1 ≤ pathLog V q i u ∧ JetsAt S K P (pathLog V q i) u)
    (fun i K K' P P' q u hK _ hP h => ⟨h.1, h.2.mono hK hP h.1⟩)
    (fun i => by
      obtain ⟨K, P, _, ht⟩ := (hall i).jets
      exact ⟨K, P, (hf1 i).and ht⟩)
  obtain ⟨KG, PG, hKG, h₂⟩ := Tail.uniform (s := startOf V) (ι := Fin m × Fin m)
    (p := fun x K P q u => x.1 < x.2 → 1 ≤ gapFun V q x.1 x.2 u ∧ JetsAt S K P (gapFun V q x.1 x.2) u)
    (fun x K K' P P' q u hK _ hP h hlt => ⟨(h hlt).1, (h hlt).2.mono hK hP (h hlt).1⟩)
    (fun x => by
      by_cases hlt : x.1 < x.2
      · obtain ⟨K, P, _, ht⟩ := (hall x.1).gap_jets x.2 hlt
        exact ⟨K, P, (((hall x.1).gap_large x.2 hlt 1).and ht).mono fun q u _ h _ => h⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hlt⟩)
  obtain ⟨KV, PV, hKV, h₃⟩ := Tail.uniform (s := startOf V)
    (p := fun i K P q u => 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i → VJ S (K * pathLog V q i u * plog P (pathLog V q i u)) (vfun V q sign j i u) (segOf V q j u))
    (fun i K K' P P' q u hK hK' hP h =>
      ⟨h.1, fun sign j hj => (h.2 sign j hj).mono (bound_mono h.1 hK hK' hP)⟩)
    (fun i => by
      obtain ⟨K, P, _, ht⟩ := (hc i).vjets
      exact ⟨K, P, (hf1 i).and ht⟩)
  obtain ⟨KW, PW, hKW, h₄⟩ := Tail.uniform (s := startOf V) (ι := Fin m × Fin m)
    (p := fun x K P q u => x.1 < x.2 → 1 ≤ gapFun V q x.1 x.2 u ∧ ∀ sign j, j ≤ x.1 → VJ S (K * gapFun V q x.1 x.2 u * plog P (gapFun V q x.1 x.2 u))
        (vgap V q sign j x.1 x.2 u) (segOf V q j u))
    (fun x K K' P P' q u hK hK' hP h hlt =>
      ⟨(h hlt).1, fun sign j hj => ((h hlt).2 sign j hj).mono (bound_mono (h hlt).1 hK hK' hP)⟩)
    (fun x => by
      by_cases hlt : x.1 < x.2
      · obtain ⟨K, P, _, ht⟩ := (hc x.1).gaps x.2 hlt
        exact ⟨K, P, (((hall x.1).gap_large x.2 hlt 1).and ht).mono fun q u _ h _ => h⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hlt⟩)
  obtain ⟨CA, _P5, hCA, h₅⟩ := Tail.uniform (s := startOf V)
    (p := fun (i : Fin m) K (_ : ℕ) q u => ∀ h : i.val + 1 < m,
      0 ≤ deriv (pathLog V q (succNode i h)) u ∧ deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤ K * deriv (pathLog V q (succNode i h)) u)
    (fun i K K' P P' q u hK _ _ h hh =>
      ⟨(h hh).1, (h hh).2.trans (mul_le_mul_of_nonneg_right hK (h hh).1)⟩)
    (fun i => by
      by_cases hh : i.val + 1 < m
      · obtain ⟨C, ht⟩ := (hall i).adjacent hh
        exact ⟨C, 0, ((rate_pos (hall (succNode i hh))).and ht).mono
          fun q u _ h _ => ⟨h.1.le, h.2⟩⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hh⟩)
  obtain ⟨CL, _P6, hCL, h₆⟩ := Tail.uniform (s := startOf V)
    (p := fun (i : Fin m) K (_ : ℕ) q u => ∀ h : i.val + 1 < m,
      0 ≤ entering V q i ∧ 0 ≤ pathLog V q (succNode i h) u ∧ Real.log (1 + gapFun V q i (succNode i h) u) ≤ K * entering V q i + K * pathLog V q (succNode i h) u)
    (fun i K K' P P' q u hK _ _ h hh => ⟨(h hh).1, (h hh).2.1, (h hh).2.2.trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (h hh).1)
        (mul_le_mul_of_nonneg_right hK (h hh).2.1))⟩)
    (fun i => by
      by_cases hh : i.val + 1 < m
      · obtain ⟨C, ht⟩ := (hall i).log_gap hh
        exact ⟨C, 0, ((pathLog_nonneg (hall (succNode i hh))).and ht).mono
          fun q u _ h _ => ⟨by linarith [entering_ge (V := V) q i], h.1, h.2⟩⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hh⟩)
  obtain ⟨CS, _P7, hCS, h₇⟩ := Tail.uniform (s := startOf V)
    (p := fun (i : Fin m) K (_ : ℕ) q u => ∀ h : i.val + 1 < m, ∀ K', K ≤ K' → 1 ≤ K' → K' < entering V q i →
        Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / K' ≤ deriv (pathLog V q i) u)
    (fun i K K' P P' q u hK _ _ h hh K'' hK'' => h hh K'' (hK.trans hK''))
    (fun i => by
      by_cases hh : i.val + 1 < m
      · obtain ⟨C, hC, ht⟩ := (hall i).speed hh
        exact ⟨C, 0, ht.mono fun q u _ h _ K' hK' _ hlt =>
          (div_le_div_of_nonneg_left (by positivity) hC hK').trans (h (lt_of_le_of_lt hK' hlt))⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hh⟩)
  have h₈ := Tail.all (fun i => (hall i).exp_le)
  have h₉ := Tail.all (fun i => (hall i).growth)
  have h₁₀ := Tail.all (ι := Fin m × Fin m) (s := startOf V)
    (p := fun x q u => x.1 < x.2 → gapFun V q x.1 x.2 u / 2 ≤ deriv (gapFun V q x.1 x.2) u)
    (fun x => by
      by_cases hlt : x.1 < x.2
      · exact ((hall x.1).gap_growth x.2 hlt).mono fun q u _ h _ => h
      · exact Tail.of_forall fun q u _ h => absurd h hlt)
  have h₁₁ := Tail.start_ge (tendsto_startOf V) 0
  have h₁₂ := ratePos hall
  have h₁₃ := Tail.all (ι := Fin m × Fin m) (s := startOf V)
    (p := fun x q u => x.1 ≤ x.2 → deriv (pathLog V q x.2) u ≤ deriv (pathLog V q x.1) u)
    (fun x => by
      by_cases hle : x.1 ≤ x.2
      · exact (rate_le_of_le hle (hall x.1)).mono fun q u _ h _ => h
      · exact Tail.of_forall fun q u _ h => absurd h hle)
  have h₁₄ := Tail.all (fun i => cgood_close hall hJ hS2 (hc i) one_pos)
  obtain ⟨DJ, hDJ1, hDJ⟩ := exists_poly_exp_half PJ
  obtain ⟨DV, hDV1, hDV⟩ := exists_poly_exp_half PV
  obtain ⟨DW, hDW1, hDW⟩ := exists_poly_exp_half PW
  obtain ⟨DF, hDF1, hDF⟩ := exists_poly_exp_half (PV + 1)
  choose DE hDE1 hDE using fun p : ℕ => exists_poly_exp_half (p + 1)
  have hDJ0 : 0 < DJ := by linarith
  have hDV0 : 0 < DV := by linarith
  have hDW0 : 0 < DW := by linarith
  have hDE0 : ∀ p, 0 < DE p := fun p => by linarith [hDE1 p]
  have hW0 : 0 < V.width := by linarith
  set W := V.width with hWdef
  set Eerr : ℝ := 4 * (KJ * DJ + KV * DV * (W ^ 2 + W) + KW * W * DW) with hEerr
  have hEerr0 : 0 ≤ Eerr := by positivity
  set Q : ℝ := Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * ((1 + KV) ^ S * DF ^ S)) with hQ
  have hQ1 : 1 ≤ Q := by
    have a1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have a2 : (1 : ℝ) ≤ S.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
    have a3 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
    have a4 : (1 : ℝ) ≤ (1 + KV) ^ S := one_le_pow₀ (by linarith)
    have a5 : 1 ≤ DF ^ S := one_le_pow₀ hDF1
    exact one_le_mul_of_one_le_of_one_le a1
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a3)
        (one_le_mul_of_one_le_of_one_le a4 a5))
  set CF : ℝ := Real.log Q + 1 + S / 2 with hCF
  have hCF0 : 0 ≤ CF := by have := Real.log_nonneg hQ1; positivity
  set CE : ℝ := 2 * Real.log (2 + KJ) + (PJ + 1) * CL with hCE
  have hCE0 : 0 ≤ CE := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + KJ by linarith); positivity
  set C : ℝ := KJ + KG + CA + CE + CS + CF + KV + KW + 1 with hC
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hKJC : KJ ≤ C := by linarith
  have hKGC : KG ≤ C := by linarith
  have hCAC : CA ≤ C := by linarith
  have hCEC : CE ≤ C := by linarith
  have hCSC : CS ≤ C := by linarith
  have hCFC : CF ≤ C := by linarith
  have hKVC : KV ≤ C := by linarith
  have hKWC : KW ≤ C := by linarith
  set PP := PJ + PG + PV + PW with hPP
  have hPV : PV ≤ PP := by omega
  have hPW : PW ≤ PP := by omega
  have hPJ : PJ ≤ PP := by omega
  have hPG : PG ≤ PP := by omega
  have hCe0 : 0 ≤ ((PJ : ℝ) + 1) * (CL + 1) := by positivity
  have key : ∃ S' : ℝ, startOf V q ≤ S' ∧ Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S') := by
    obtain ⟨M₁, g₁⟩ := h₁ q
    obtain ⟨M₂, g₂⟩ := h₂ q
    obtain ⟨M₃, g₃⟩ := h₃ q
    obtain ⟨M₄, g₄⟩ := h₄ q
    obtain ⟨M₅, g₅⟩ := h₅ q
    obtain ⟨M₆, g₆⟩ := h₆ q
    obtain ⟨M₇, g₇⟩ := h₇ q
    obtain ⟨M₈, g₈⟩ := h₈ q
    obtain ⟨M₉, g₉⟩ := h₉ q
    obtain ⟨M₁₀, g₁₀⟩ := h₁₀ q
    obtain ⟨M₁₁, g₁₁⟩ := h₁₁ q
    obtain ⟨M₁₃, g₁₃⟩ := h₁₃ q
    obtain ⟨M₁₄, g₁₄⟩ := h₁₄ q
    obtain ⟨M₁₂, g₁₂⟩ := h₁₂ q
    obtain ⟨s₀, -, -, hpos₀⟩ := g₁₂ (max (startOf V q) M₁₂ + 1)
      (by have := le_max_left (startOf V q) M₁₂; linarith)
      (by have := le_max_right (startOf V q) M₁₂; linarith)
    obtain ⟨S', hS'⟩ := exists_ge_list [startOf V q, s₀, M₁, M₂, M₃, M₄, M₅, M₆, M₇, M₈, M₉, M₁₀, M₁₁, M₁₃, M₁₄]
    have b0 : ∀ u, S' < u → startOf V q < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have bs : ∀ u, S' < u → s₀ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₁ : ∀ u, S' < u → M₁ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₂ : ∀ u, S' < u → M₂ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₃ : ∀ u, S' < u → M₃ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₄ : ∀ u, S' < u → M₄ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₅ : ∀ u, S' < u → M₅ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₆ : ∀ u, S' < u → M₆ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₇ : ∀ u, S' < u → M₇ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₈ : ∀ u, S' < u → M₈ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₉ : ∀ u, S' < u → M₉ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₁₀ : ∀ u, S' < u → M₁₀ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₁₁ : ∀ u, S' < u → M₁₁ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₁₃ : ∀ u, S' < u → M₁₃ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have b₁₄ : ∀ u, S' < u → M₁₄ < u := fun u hu => (hS' _ (by simp)).trans_lt hu
    have hS0 : startOf V q ≤ S' := hS' _ (by simp)
    have hsubR : ∀ j, angularRange (V.path q) j V.width S' ⊆
        angularRange (V.path q) j V.width ((V.path q).anchor - B) := fun j z hz => ⟨b0 z.re hz.1, hz.2⟩
    have H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u := fun u hu => g₁ u (b0 u hu) (b₁ u hu)
    have H2 : ∀ u, S' < u → ∀ i l, i < l → 1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u := fun u hu i l hil => g₂ u (b0 u hu) (b₂ u hu) (i, l) hil
    have H3 : ∀ u, S' < u → ∀ i, 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i → VJ S (KV * pathLog V q i u * plog PV (pathLog V q i u)) (vfun V q sign j i u)
          (segOf V q j u) := fun u hu => g₃ u (b0 u hu) (b₃ u hu)
    have H4 : ∀ u, S' < u → ∀ i l, i < l → 1 ≤ gapFun V q i l u ∧ ∀ sign j, j ≤ i → VJ S (KW * gapFun V q i l u * plog PW (gapFun V q i l u))
          (vgap V q sign j i l u) (segOf V q j u) := fun u hu i l hil => g₄ u (b0 u hu) (b₄ u hu) (i, l) hil
    have H5 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ deriv (pathLog V q (succNode i h)) u ∧ deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤ CA * deriv (pathLog V q (succNode i h)) u :=
      fun u hu => g₅ u (b0 u hu) (b₅ u hu)
    have H6 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ entering V q i ∧ 0 ≤ pathLog V q (succNode i h) u ∧ Real.log (1 + gapFun V q i (succNode i h) u) ≤ CL * entering V q i + CL * pathLog V q (succNode i h) u :=
      fun u hu => g₆ u (b0 u hu) (b₆ u hu)
    have H7 : ∀ u, S' < u → ∀ i (_ : i.val + 1 < m), ∀ K', CS ≤ K' → 1 ≤ K' → K' < entering V q i → Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / K' ≤
            deriv (pathLog V q i) u := fun u hu => g₇ u (b0 u hu) (b₇ u hu)
    have H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u := fun u hu => g₈ u (b0 u hu) (b₈ u hu)
    have H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u := fun u hu => g₉ u (b0 u hu) (b₉ u hu)
    have H10 : ∀ u, S' < u → ∀ i l, i < l → gapFun V q i l u / 2 ≤ deriv (gapFun V q i l) u := fun u hu i l hil => g₁₀ u (b0 u hu) (b₁₀ u hu) (i, l) hil
    have H11 : ∀ u, S' < u → 0 < u := fun u hu => g₁₁ u (b0 u hu) (b₁₁ u hu)
    have H12 : ∀ j u, S' < u → 0 < (V.path q).rate j u := fun j u hu => hpos₀ j u (bs u hu)
    have H13 : ∀ u, S' < u → ∀ i l, i ≤ l → deriv (pathLog V q l) u ≤ deriv (pathLog V q i) u := fun u hu i l hil => g₁₃ u (b0 u hu) (b₁₃ u hu) (i, l) hil
    have H14 : ∀ u, S' < u → ∀ i sign j, j ≤ i → ∀ w ∈ segOf V q j u,
        |(vfun V q sign j i u w).re - pathLog V q i u| ≤ 1 := fun u hu i sign j hj w hw => (g₁₄ u (b0 u hu) (b₁₄ u hu) i sign j hj w hw).1
    have hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i → z ∈ angularRange (V.path q) j V.width S' → startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧ |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re := by
      intro j i z hj hz
      obtain ⟨hu, hw⟩ := mem_seg_of_range (hsubR j hz)
      have hipos : 0 < deriv (pathLog V q i) z.re := H12 i z.re hz.1
      have hwle := abs_le_of_seg hw (H13 z.re hz.1 j i hj) hipos
      exact ⟨hu, hw, H12 j z.re hz.1, hipos, by rwa [le_div_iff₀ hipos] at hwle, hz.1⟩
    refine ⟨S', hS0, ⟨Auxiliary.PathEstimates.ofBase {
      path_domain := fun j => (hsubR j).trans (V.path_domain q (first_le V q) j)
      determination_domain := fun sign j => (hsubR j).trans (V.domain q (first_le V q) sign j)
      constant := C
      constant_positive := by linarith
      polylogPower := PP
      error := expModulus Eerr hEerr0 id tendsto_id
      positive := estimate_positive (hJ := hJ) (H8 := H8) (H11 := H11) (H12 := H12)
      diverges := estimate_diverges (hJ := hJ) (H8 := H8)
      rate_diverges := estimate_rate_diverges (hJ := hJ) (H8 := H8) (H9 := H9)
      gap_diverges := estimate_gap_diverges (hJ := hJ) (hKG := hKG) (H2 := H2) (H10 := H10)
      first_bounds := estimate_first_bounds (hS2 := hS2) (hJ := hJ) (hKJ := hKJ) (hC1 := hC1) (hC0 := hC0) (hKJC := hKJC) (hPJ := hPJ)
        (H1 := H1) (H9 := H9)
      gaps := estimate_gaps (hS2 := hS2) (hJ := hJ) (hKG := hKG) (hC1 := hC1) (hC0 := hC0) (hKGC := hKGC) (hPG := hPG) (H2 := H2)
        (H10 := H10)
      rate_order := estimate_rate_order (hJ := hJ) (hKG := hKG) (H2 := H2) (H10 := H10)
      adjacent_speed := estimate_adjacent_speed (hJ := hJ) (hCA := hCA) (hC1 := hC1) (hC0 := hC0) (hCAC := hCAC) (H5 := H5)
      jets := estimate_jets (hJ := hJ) (hNS := hNS) (hKJ := hKJ) (hC1 := hC1) (hC0 := hC0) (hKJC := hKJC) (hPJ := hPJ)
        (H1 := H1)
      gap_jets := estimate_gap_jets (hJ := hJ) (hNS := hNS) (hKG := hKG) (hC1 := hC1) (hC0 := hC0) (hKGC := hKGC)
        (hPG := hPG) (H2 := H2)
      second_small := estimate_second_small (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV) (hKW := hKW)
        (hDJ := hDJ) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0) (H1 := H1) (H8 := H8)
        (H9 := H9)
      angular_real := estimate_angular_real (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV) (hKW := hKW)
        (hDV := hDV) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0) (H3 := H3) (H8 := H8)
        (H9 := H9) (hsetup := hsetup)
      angular_imaginary := estimate_angular_imaginary (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV)
        (hKW := hKW) (hDV := hDV) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0)
        (H3 := H3) (H8 := H8) (H9 := H9) (hsetup := hsetup)
      angular_gap := estimate_angular_gap (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV) (hKW := hKW)
        (hDW := hDW) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0) (H1 := H1) (H4 := H4)
        (H8 := H8) (H9 := H9) (H10 := H10) (hsetup := hsetup)
      angular_speed := estimate_angular_speed (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV) (hKW := hKW)
        (hDV := hDV) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0) (hsubR := hsubR)
        (H3 := H3) (H8 := H8) (H9 := H9) (hsetup := hsetup)
      vertical_real_speed := estimate_vertical_real_speed (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKJ := hKJ) (hKV := hKV)
        (hKW := hKW) (hDV := hDV) (hEerr := hEerr) (hDJ0 := hDJ0) (hDV0 := hDV0) (hDW0 := hDW0) (hEerr0 := hEerr0)
        (hsubR := hsubR) (H3 := H3) (H8 := H8) (H9 := H9) (hsetup := hsetup)
      vertical_jets := estimate_vertical_jets (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKV := hKV) (hC1 := hC1) (hC0 := hC0)
        (hKVC := hKVC) (hPV := hPV) (H3 := H3) (hsetup := hsetup)
      vertical_gap_jets := estimate_vertical_gap_jets (hW0 := hW0) (hJ := hJ) (hS2 := hS2) (hKW := hKW) (hC1 := hC1)
        (hC0 := hC0) (hKWC := hKWC) (hPW := hPW) (H4 := H4) (hsetup := hsetup)
      free_jets := estimate_free_jets (hW0 := hW0) (hJ := hJ) (hNS := hNS) (hKV := hKV) (hDF1 := hDF1) (hDF := hDF)
        (hQ := hQ) (hCF := hCF) (hQ1 := hQ1) (hCF0 := hCF0) (hC1 := hC1) (hC0 := hC0) (hCFC := hCFC) (H3 := H3)
        (H14 := H14) (hsetup := hsetup)
      exceptional_error := fun p => expModulus (((PJ : ℝ) + 1) * (CL + 1) * DE p)
        (mul_nonneg hCe0 (hDE0 p).le) Real.exp Real.tendsto_exp_atTop
      exceptional := estimate_exceptional (hS2 := hS2) (hJ := hJ) (hKJ := hKJ) (hKG := hKG) (hCL := hCL) (hDE := hDE) (hDE0 := hDE0)
        (hCE := hCE) (hCE0 := hCE0) (hC1 := hC1) (hC0 := hC0) (hCEC := hCEC) (hCe0 := hCe0) (H1 := H1) (H2 := H2)
        (H6 := H6) (H8 := H8) (H12 := H12)
      exceptional_speed := estimate_exceptional_speed (hJ := hJ) (hCS := hCS) (hC1 := hC1) (hC0 := hC0) (hCSC := hCSC)
        (H7 := H7) } (Auxiliary.ControlledPathVariations.determination_defect V (first_le V q) hS0)⟩⟩
  exact key
end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
