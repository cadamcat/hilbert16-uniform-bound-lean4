import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathHorizontalPhase
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxDerived
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxInduction
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxSetup
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxValues
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealCapped
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealDependent
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealInduction
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealPaths
import Hilbert16.OneRateLayers.PathSupply.OnPath.Tail
import Hilbert16.OneRateLayers.PathSupply.OnPath.Uniform
/-!
# Real and angular estimates far out on each selected path

The node and gap controls, valid sufficiently far out on each path, give
every field of the path estimates from a start depending on the path, with
constants, the modulus `E e^(-u/2)` and the exceptional moduli
`E_p exp(-e^u / 2)` common to all paths.
Source: 02-flags.tex:366–407,409–553,793–835.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem entering_ge (q : ℕ) (i : Fin m) : 1 / 2 ≤ entering V q i := by
  unfold entering FreePath.exceptional
  split
  · norm_num
  · rename_i x hx
    have hx0 := (V.path q).uncapped_positive i x hx
    have h1 := log_two_ge_half
    have h2 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
    linarith

theorem logarithm_eq_vfun (q : ℕ) (sign : Bool) (j i : Fin m) (z : ℂ) :
    (V.determination q sign j).logarithm i z = vfun V q sign j i z.re z.im := by
  simp only [vfun]
  congr 1
  rw [mul_comm]; exact (Complex.re_add_im z).symm

theorem mem_seg_of_range {q : ℕ} {j : Fin m} {z : ℂ}
    (hz : z ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B)) :
    startOf V q < z.re ∧ z.im ∈ segOf V q j z.re := ⟨hz.1, abs_lt.1 hz.2⟩

theorem exists_ge_list (l : List ℝ) : ∃ S, ∀ x ∈ l, x ≤ S := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨max a S, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (hS x hx).trans (le_max_right _ _)

set_option maxHeartbeats 4000000 in
theorem path_estimates (hA : Saturated A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) (hSJ : S ≤ J) {N : ℕ}
    (hNS : N ≤ S) (q : ℕ) : ∃ S' : ℝ, startOf V q ≤ S' ∧
      Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S') := by
  classical
  have hall : ∀ i, Good V S i := good_all hA (by omega) hSJ
  have hc : ∀ i, CGood V S i := cgood_all hA hJ hS2 hSJ
  have hW4 : 4 ≤ V.width := V.width_large
  have hf1 : ∀ i, Tail (startOf V) (fun q u => 1 ≤ pathLog V q i u) := fun i =>
    ((hall i).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)).mono
      fun q u _ ⟨h1, h2⟩ => (Real.one_le_exp h2.le).trans h1
  -- uniform constants
  obtain ⟨KJ, PJ, hKJ, h₁⟩ := Tail.uniform (s := startOf V)
    (p := fun i K P q u => 1 ≤ pathLog V q i u ∧ JetsAt S K P (pathLog V q i) u)
    (fun i K K' P P' q u hK _ hP h => ⟨h.1, h.2.mono hK hP h.1⟩)
    (fun i => by
      obtain ⟨K, P, _, ht⟩ := (hall i).jets
      exact ⟨K, P, (hf1 i).and ht⟩)
  obtain ⟨KG, PG, hKG, h₂⟩ := Tail.uniform (s := startOf V) (ι := Fin m × Fin m)
    (p := fun x K P q u => x.1 < x.2 →
      1 ≤ gapFun V q x.1 x.2 u ∧ JetsAt S K P (gapFun V q x.1 x.2) u)
    (fun x K K' P P' q u hK _ hP h hlt => ⟨(h hlt).1, (h hlt).2.mono hK hP (h hlt).1⟩)
    (fun x => by
      by_cases hlt : x.1 < x.2
      · obtain ⟨K, P, _, ht⟩ := (hall x.1).gap_jets x.2 hlt
        exact ⟨K, P, (((hall x.1).gap_large x.2 hlt 1).and ht).mono fun q u _ h _ => h⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hlt⟩)
  obtain ⟨KV, PV, hKV, h₃⟩ := Tail.uniform (s := startOf V)
    (p := fun i K P q u => 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i →
      VJ S (K * pathLog V q i u * plog P (pathLog V q i u)) (vfun V q sign j i u) (segOf V q j u))
    (fun i K K' P P' q u hK hK' hP h =>
      ⟨h.1, fun sign j hj => (h.2 sign j hj).mono (bound_mono h.1 hK hK' hP)⟩)
    (fun i => by
      obtain ⟨K, P, _, ht⟩ := (hc i).vjets
      exact ⟨K, P, (hf1 i).and ht⟩)
  obtain ⟨KW, PW, hKW, h₄⟩ := Tail.uniform (s := startOf V) (ι := Fin m × Fin m)
    (p := fun x K P q u => x.1 < x.2 → 1 ≤ gapFun V q x.1 x.2 u ∧ ∀ sign j, j ≤ x.1 →
      VJ S (K * gapFun V q x.1 x.2 u * plog P (gapFun V q x.1 x.2 u))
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
      0 ≤ deriv (pathLog V q (succNode i h)) u ∧
      deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤
        K * deriv (pathLog V q (succNode i h)) u)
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
      0 ≤ entering V q i ∧ 0 ≤ pathLog V q (succNode i h) u ∧
      Real.log (1 + gapFun V q i (succNode i h) u) ≤
        K * entering V q i + K * pathLog V q (succNode i h) u)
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
    (p := fun (i : Fin m) K (_ : ℕ) q u => ∀ h : i.val + 1 < m, ∀ K', K ≤ K' → 1 ≤ K' →
      K' < entering V q i →
        Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / K' ≤ deriv (pathLog V q i) u)
    (fun i K K' P P' q u hK _ _ h hh K'' hK'' => h hh K'' (hK.trans hK''))
    (fun i => by
      by_cases hh : i.val + 1 < m
      · obtain ⟨C, hC, ht⟩ := (hall i).speed hh
        exact ⟨C, 0, ht.mono fun q u _ h _ K' hK' _ hlt =>
          (div_le_div_of_nonneg_left (by positivity) hC hK').trans (h (lt_of_le_of_lt hK' hlt))⟩
      · exact ⟨0, 0, Tail.of_forall fun q u _ h => absurd h hh⟩)
  -- tail facts without constants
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
  -- constants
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
  -- the estimates on each path of the tail
  have key : ∃ S' : ℝ, startOf V q ≤ S' ∧
      Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S') := by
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
        angularRange (V.path q) j V.width ((V.path q).anchor - B) :=
      fun j z hz => ⟨b0 z.re hz.1, hz.2⟩
    have H1 : ∀ u, S' < u → ∀ i,
        1 ≤ pathLog V q i u ∧ JetsAt S KJ PJ (pathLog V q i) u :=
      fun u hu => g₁ u (b0 u hu) (b₁ u hu)
    have H2 : ∀ u, S' < u → ∀ i l, i < l →
        1 ≤ gapFun V q i l u ∧ JetsAt S KG PG (gapFun V q i l) u :=
      fun u hu i l hil => g₂ u (b0 u hu) (b₂ u hu) (i, l) hil
    have H3 : ∀ u, S' < u → ∀ i, 1 ≤ pathLog V q i u ∧ ∀ sign j, j ≤ i →
        VJ S (KV * pathLog V q i u * plog PV (pathLog V q i u)) (vfun V q sign j i u)
          (segOf V q j u) :=
      fun u hu => g₃ u (b0 u hu) (b₃ u hu)
    have H4 : ∀ u, S' < u → ∀ i l, i < l → 1 ≤ gapFun V q i l u ∧ ∀ sign j, j ≤ i →
        VJ S (KW * gapFun V q i l u * plog PW (gapFun V q i l u))
          (vgap V q sign j i l u) (segOf V q j u) :=
      fun u hu i l hil => g₄ u (b0 u hu) (b₄ u hu) (i, l) hil
    have H5 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ deriv (pathLog V q (succNode i h)) u ∧
        deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤
          CA * deriv (pathLog V q (succNode i h)) u :=
      fun u hu => g₅ u (b0 u hu) (b₅ u hu)
    have H6 : ∀ u, S' < u → ∀ i (h : i.val + 1 < m),
        0 ≤ entering V q i ∧ 0 ≤ pathLog V q (succNode i h) u ∧
        Real.log (1 + gapFun V q i (succNode i h) u) ≤
          CL * entering V q i + CL * pathLog V q (succNode i h) u :=
      fun u hu => g₆ u (b0 u hu) (b₆ u hu)
    have H7 : ∀ u, S' < u → ∀ i (_ : i.val + 1 < m), ∀ K', CS ≤ K' → 1 ≤ K' →
        K' < entering V q i →
          Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / K' ≤
            deriv (pathLog V q i) u :=
      fun u hu => g₇ u (b0 u hu) (b₇ u hu)
    have H8 : ∀ u, S' < u → ∀ i, Real.exp u ≤ pathLog V q i u :=
      fun u hu => g₈ u (b0 u hu) (b₈ u hu)
    have H9 : ∀ u, S' < u → ∀ i, pathLog V q i u / 2 ≤ deriv (pathLog V q i) u :=
      fun u hu => g₉ u (b0 u hu) (b₉ u hu)
    have H10 : ∀ u, S' < u → ∀ i l, i < l →
        gapFun V q i l u / 2 ≤ deriv (gapFun V q i l) u :=
      fun u hu i l hil => g₁₀ u (b0 u hu) (b₁₀ u hu) (i, l) hil
    have H11 : ∀ u, S' < u → 0 < u := fun u hu => g₁₁ u (b0 u hu) (b₁₁ u hu)
    have H12 : ∀ j u, S' < u → 0 < (V.path q).rate j u :=
      fun j u hu => hpos₀ j u (bs u hu)
    have H13 : ∀ u, S' < u → ∀ i l, i ≤ l →
        deriv (pathLog V q l) u ≤ deriv (pathLog V q i) u :=
      fun u hu i l hil => g₁₃ u (b0 u hu) (b₁₃ u hu) (i, l) hil
    have H14 : ∀ u, S' < u → ∀ i sign j, j ≤ i → ∀ w ∈ segOf V q j u,
        |(vfun V q sign j i u w).re - pathLog V q i u| ≤ 1 :=
      fun u hu i sign j hj w hw => (g₁₄ u (b0 u hu) (b₁₄ u hu) i sign j hj w hw).1
    -- common pointwise setup on angular ranges
    have hsetup : ∀ {j i : Fin m} {z : ℂ}, j ≤ i →
        z ∈ angularRange (V.path q) j V.width S' →
        startOf V q < z.re ∧ z.im ∈ segOf V q j z.re ∧ 0 < (V.path q).rate j z.re ∧
          0 < deriv (pathLog V q i) z.re ∧
          |z.im| * deriv (pathLog V q i) z.re ≤ W ∧ S' < z.re := by
      intro j i z hj hz
      obtain ⟨hu, hw⟩ := mem_seg_of_range (hsubR j hz)
      have hipos : 0 < deriv (pathLog V q i) z.re := H12 i z.re hz.1
      have hwle := abs_le_of_seg hw (H13 z.re hz.1 j i hj) hipos
      exact ⟨hu, hw, H12 j z.re hz.1, hipos, by rwa [le_div_iff₀ hipos] at hwle, hz.1⟩
    refine ⟨S', hS0, ⟨PathEstimates.ofBase {
      path_domain := fun j => (hsubR j).trans (V.path_domain q (first_le V q) j)
      determination_domain := fun sign j => (hsubR j).trans (V.domain q (first_le V q) sign j)
      constant := C
      constant_positive := by linarith
      polylogPower := PP
      error := expModulus Eerr hEerr0 id tendsto_id
      positive := fun i u hu =>
        ⟨lt_of_lt_of_le (Real.one_lt_exp_iff.2 (H11 u hu)) (H8 u hu i), H12 i u hu⟩
      diverges := fun i => tendsto_atTop_mono' _
        ((eventually_gt_atTop S').mono fun u hu => H8 u hu i) Real.tendsto_exp_atTop
      rate_diverges := fun i => tendsto_atTop_mono' _
        ((eventually_gt_atTop S').mono fun u hu => by
          have h8 := H8 u hu i
          have h9 := H9 u hu i
          show Real.exp u / 2 ≤ deriv (pathLog V q i) u
          linarith) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
      gap_diverges := fun i j hij => tendsto_of_deriv_ge (g := gapFun V q i j)
        (((gapFun_smooth q i j) 1).differentiable (by norm_num)) (s := S')
        (c := 1 / 2) (by norm_num) (fun u hu => by
          have a := H10 u hu i j hij
          have b := (H2 u hu i j hij).1
          linarith)
      first_bounds := fun i u hu => ⟨H9 u hu i, by
        obtain ⟨h1, hj⟩ := H1 u hu i
        have := hj 1 le_rfl (by omega)
        rw [iteratedDeriv_one] at this
        exact (le_abs_self _).trans (this.trans (bound_mono h1 hKJC hC0 hPJ))⟩
      gaps := fun i j u hij hu => by
        have a := H10 u hu i j hij
        obtain ⟨b1, b2⟩ := H2 u hu i j hij
        have c := b2 1 le_rfl (by omega)
        rw [iteratedDeriv_one] at c
        rw [deriv_gapFun] at a c
        exact ⟨a, (le_abs_self _).trans (c.trans (bound_mono b1 hKGC hC0 hPG))⟩
      rate_order := fun i j u hij hu => by
        have a := H10 u hu i j hij
        have b := (H2 u hu i j hij).1
        rw [deriv_gapFun] at a
        show deriv (pathLog V q j) u < deriv (pathLog V q i) u
        simp only [gapFun] at a b
        linarith
      adjacent_speed := fun i h u hu => by
        obtain ⟨a, b⟩ := H5 u hu i h
        rw [deriv_gapFun] at b
        exact b.trans (mul_le_mul_of_nonneg_right hCAC a)
      jets := fun i r u hr hrN hu => by
        obtain ⟨h1, hj⟩ := H1 u hu i
        refine (le_of_eq (congrArg norm (realJet_ofReal (pathLog_smooth V q i) r u))).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hj r hr (hrN.trans hNS)).trans (bound_mono h1 hKJC hC0 hPJ)
      gap_jets := fun i j r u hij hr hrN hu => by
        obtain ⟨h1, hj⟩ := H2 u hu i j hij
        refine (le_of_eq (congrArg norm (realJet_ofReal (gapFun_smooth q i j) r u))).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hj r hr (hrN.trans hNS)).trans (bound_mono h1 hKGC hC0 hPG)
      second_small := fun i u hu => by
        obtain ⟨h1, hj⟩ := H1 u hu i
        have h2 := hj 2 (by norm_num) hS2
        have e : deriv ((V.path q).rate i) u = iteratedDeriv 2 (pathLog V q i) u := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
        rw [e]
        have hp := plog_le_mul_exp hDJ h1 (H8 u hu i)
        obtain ⟨-, -, a3⟩ := arith_node (w := 0) (W := W) hKJ h1 (H9 u hu i) hW0.le
          (by simp; linarith) (plog_nonneg h1 PJ) hp
        show |iteratedDeriv 2 (pathLog V q i) u| ≤
          Eerr * Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2
        refine h2.trans (a3.trans ?_)
        have hE : 4 * KJ * DJ ≤ Eerr := by
          have : 0 ≤ KV * DV * (W ^ 2 + W) + KW * W * DW := by positivity
          simp only [hEerr]; nlinarith
        have := Real.exp_pos (-(u / 2))
        calc 4 * KJ * DJ * Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2
            = (4 * KJ * DJ) * (Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2) := by ring
          _ ≤ Eerr * (Real.exp (-(u / 2)) * deriv (pathLog V q i) u ^ 2) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = _ := by ring
      angular_real := fun sign j i z hj hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        rw [logarithm_eq_vfun]
        obtain ⟨h1, hv⟩ := H3 z.re hu' i
        have hT := taylor_consequences hS2 (vfun_smooth sign i hu) (hv sign j hj)
          (vfun_zero hu hpos i) (vfun_deriv_zero hJ hu hpos i) hw
        have hp := plog_le_mul_exp hDV h1 (H8 z.re hu' i)
        obtain ⟨a1, -, -⟩ := arith_node hKV h1 (H9 z.re hu' i) hW0.le hwΛ (plog_nonneg h1 PV) hp
        refine hT.1.trans (a1.trans ?_)
        show _ ≤ Eerr * Real.exp (-(z.re / 2))
        have hE : 4 * KV * DV * W ^ 2 ≤ Eerr := by
          have : 0 ≤ KJ * DJ + KV * DV * W + KW * W * DW := by positivity
          simp only [hEerr]; nlinarith
        have := Real.exp_pos (-(z.re / 2))
        nlinarith
      angular_imaginary := fun sign j i z hj hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        rw [logarithm_eq_vfun]
        obtain ⟨h1, hv⟩ := H3 z.re hu' i
        have hT := taylor_consequences hS2 (vfun_smooth sign i hu) (hv sign j hj)
          (vfun_zero hu hpos i) (vfun_deriv_zero hJ hu hpos i) hw
        have hp := plog_le_mul_exp hDV h1 (H8 z.re hu' i)
        obtain ⟨-, a2, -⟩ := arith_node hKV h1 (H9 z.re hu' i) hW0.le hwΛ (plog_nonneg h1 PV) hp
        refine hT.2.1.trans ?_
        show _ ≤ Eerr * Real.exp (-(z.re / 2)) * |z.im| * deriv (pathLog V q i) z.re
        have hE : 4 * KV * DV * W ≤ Eerr := by
          have : 0 ≤ KJ * DJ + KV * DV * W ^ 2 + KW * W * DW := by positivity
          simp only [hEerr]; nlinarith
        have he := Real.exp_pos (-(z.re / 2))
        have hw0 := abs_nonneg z.im
        set M := KV * pathLog V q i z.re * plog PV (pathLog V q i z.re)
        calc M * z.im ^ 2 = M * |z.im| * |z.im| := by rw [← sq_abs]; ring
          _ ≤ 4 * KV * DV * Real.exp (-(z.re / 2)) * W * deriv (pathLog V q i) z.re * |z.im| :=
              mul_le_mul_of_nonneg_right a2 hw0
          _ = (4 * KV * DV * W) * (Real.exp (-(z.re / 2)) * |z.im| *
                deriv (pathLog V q i) z.re) := by ring
          _ ≤ Eerr * (Real.exp (-(z.re / 2)) * |z.im| * deriv (pathLog V q i) z.re) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = _ := by ring
      angular_gap := fun sign j i l z hj hil hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        rw [logarithm_eq_vfun, logarithm_eq_vfun]
        obtain ⟨hg1, hv⟩ := H4 z.re hu' i l hil
        have hd0 : ∀ n : Fin m, DifferentiableAt ℝ (vfun V q sign j n z.re) 0 := fun n =>
          ((vfun_smooth sign n hu).contDiffAt (isOpen_segOf q j z.re) (zero_mem_segOf hpos) 1)
            |>.differentiableAt (by norm_num)
        have h0 : vgap V q sign j i l z.re 0 = ((gapFun V q i l z.re : ℝ) : ℂ) := by
          simp only [vgap, gapFun]
          rw [vfun_zero hu hpos i, vfun_zero hu hpos l]; push_cast; ring
        have h0' : deriv (vgap V q sign j i l z.re) 0 = Complex.I *
            ((deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re : ℝ) : ℂ) := by
          show deriv (vfun V q sign j i z.re - vfun V q sign j l z.re) 0 = _
          rw [((hd0 i).hasDerivAt.sub (hd0 l).hasDerivAt).deriv, vfun_deriv_zero hJ hu hpos i,
            vfun_deriv_zero hJ hu hpos l]
          push_cast; ring
        have hT := taylor_consequences hS2 (vgap_smooth sign i l hu) (hv sign j hj) h0 h0' hw
        have hfi1 := (H1 z.re hu' i).1
        have hfl1 := (H1 z.re hu' l).1
        have hgfi : gapFun V q i l z.re ≤ pathLog V q i z.re := by
          simp only [gapFun]; linarith
        have hp : plog PW (gapFun V q i l z.re) ≤
            DW * Real.exp (-(z.re / 2)) * pathLog V q i z.re :=
          (plog_mono hg1 hgfi PW).trans (plog_le_mul_exp hDW hfi1 (H8 z.re hu' i))
        have hdg : gapFun V q i l z.re / 2 ≤
            deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re := by
          have := H10 z.re hu' i l hil
          rwa [deriv_gapFun] at this
        have a := arith_gap hKW hg1 (H9 z.re hu' i) (by linarith) hwΛ hdg (plog_nonneg hg1 PW)
          hp (by positivity)
        refine hT.2.1.trans (a.trans ?_)
        show _ ≤ Eerr * Real.exp (-(z.re / 2)) * |z.im| *
          (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)
        have hE : 4 * KW * W * DW ≤ Eerr := by
          have : 0 ≤ KJ * DJ + KV * DV * (W ^ 2 + W) := by positivity
          simp only [hEerr]; nlinarith
        have hdg0 : 0 ≤ deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re := by linarith
        have := Real.exp_pos (-(z.re / 2))
        have hw0 := abs_nonneg z.im
        calc 4 * KW * W * DW * Real.exp (-(z.re / 2)) * |z.im| *
              (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)
            = (4 * KW * W * DW) * (Real.exp (-(z.re / 2)) * |z.im| *
              (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)) := by ring
          _ ≤ Eerr * (Real.exp (-(z.re / 2)) * |z.im| *
              (deriv (pathLog V q i) z.re - deriv (pathLog V q l) z.re)) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = _ := by ring
      angular_speed := fun sign j i z hj hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        have hzD := V.domain q (first_le V q) sign j (hsubR j hz)
        have hdiff : DifferentiableAt ℝ ((V.determination q sign j).logarithm i) z :=
          (((V.determination q sign j).logarithm_smooth i).differentiableOn (by simp) z hzD)
            |>.differentiableAt ((V.determination q sign j).domain_open.mem_nhds hzD)
        rw [fderiv_im_I hdiff]
        obtain ⟨h1, hv⟩ := H3 z.re hu' i
        have hT := taylor_consequences hS2 (vfun_smooth sign i hu) (hv sign j hj)
          (vfun_zero hu hpos i) (vfun_deriv_zero hJ hu hpos i) hw
        have hp := plog_le_mul_exp hDV h1 (H8 z.re hu' i)
        obtain ⟨-, a2, -⟩ := arith_node hKV h1 (H9 z.re hu' i) hW0.le hwΛ (plog_nonneg h1 PV) hp
        have him : |(deriv (vfun V q sign j i z.re) z.im).im - deriv (pathLog V q i) z.re| ≤
            ‖deriv (vfun V q sign j i z.re) z.im -
              Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ)‖ := by
          have := Complex.abs_im_le_norm (deriv (vfun V q sign j i z.re) z.im -
            Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ))
          simpa using this
        refine him.trans (hT.2.2.trans (a2.trans ?_))
        show _ ≤ Eerr * Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re
        have hE : 4 * KV * DV * W ≤ Eerr := by
          have : 0 ≤ KJ * DJ + KV * DV * W ^ 2 + KW * W * DW := by positivity
          simp only [hEerr]; nlinarith
        have := Real.exp_pos (-(z.re / 2))
        calc 4 * KV * DV * Real.exp (-(z.re / 2)) * W * deriv (pathLog V q i) z.re
            = (4 * KV * DV * W) * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) := by
              ring
          _ ≤ Eerr * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = _ := by ring
      vertical_real_speed := fun sign j i z hj hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        have hzD := V.domain q (first_le V q) sign j (hsubR j hz)
        have hdiff : DifferentiableAt ℝ ((V.determination q sign j).logarithm i) z :=
          (((V.determination q sign j).logarithm_smooth i).differentiableOn (by simp) z hzD)
            |>.differentiableAt ((V.determination q sign j).domain_open.mem_nhds hzD)
        rw [fderiv_re_I hdiff]
        obtain ⟨h1, hv⟩ := H3 z.re hu' i
        have hT := taylor_consequences hS2 (vfun_smooth sign i hu) (hv sign j hj)
          (vfun_zero hu hpos i) (vfun_deriv_zero hJ hu hpos i) hw
        have hp := plog_le_mul_exp hDV h1 (H8 z.re hu' i)
        obtain ⟨-, a2, -⟩ := arith_node hKV h1 (H9 z.re hu' i) hW0.le hwΛ (plog_nonneg h1 PV) hp
        have hre : |(deriv (vfun V q sign j i z.re) z.im).re| ≤
            ‖deriv (vfun V q sign j i z.re) z.im -
              Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ)‖ := by
          have := Complex.abs_re_le_norm (deriv (vfun V q sign j i z.re) z.im -
            Complex.I * ((deriv (pathLog V q i) z.re : ℝ) : ℂ))
          simpa using this
        refine hre.trans (hT.2.2.trans (a2.trans ?_))
        show _ ≤ Eerr * Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re
        have hE : 4 * KV * DV * W ≤ Eerr := by
          have : 0 ≤ KJ * DJ + KV * DV * W ^ 2 + KW * W * DW := by positivity
          simp only [hEerr]; nlinarith
        have := Real.exp_pos (-(z.re / 2))
        calc 4 * KV * DV * Real.exp (-(z.re / 2)) * W * deriv (pathLog V q i) z.re
            = (4 * KV * DV * W) * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) := by
              ring
          _ ≤ Eerr * (Real.exp (-(z.re / 2)) * deriv (pathLog V q i) z.re) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = _ := by ring
      vertical_jets := fun sign j i r z hji hr0 hr2 hz => by
        obtain ⟨hu, hw, _, _, _, hu'⟩ := hsetup hji hz
        obtain ⟨h1, hv⟩ := H3 z.re hu' i
        have hb := hv sign j hji z.im hw r (by omega) (hr2.trans hS2)
        rw [realJet_eq_iteratedDeriv]
        change ‖iteratedDeriv r (vfun V q sign j i z.re) z.im‖ ≤
          C * pathLog V q i z.re * plog PP (pathLog V q i z.re)
        exact hb.trans (bound_mono h1 hKVC hC0 hPV)
      vertical_gap_jets := fun sign j i l r z hji hil hr0 hr2 hz => by
        obtain ⟨hu, hw, _, _, _, hu'⟩ := hsetup hji hz
        obtain ⟨hg1, hv⟩ := H4 z.re hu' i l hil
        have hb := hv sign j hji z.im hw r (by omega) (hr2.trans hS2)
        rw [realJet_eq_iteratedDeriv]
        change ‖iteratedDeriv r (vgap V q sign j i l z.re) z.im‖ ≤
          C * gapFun V q i l z.re * plog PP (gapFun V q i l z.re)
        exact hb.trans (bound_mono hg1 hKWC hC0 hPW)
      free_jets := fun j l r z hj hr hz => by
        obtain ⟨hu, hw, hpos, hipos, hwΛ, hu'⟩ := hsetup hj hz
        set u := z.re
        set w := z.im
        have hdo := (V.path q).domain_open
        have hG : DifferentiableOn ℂ (fun z => Complex.exp ((V.path q).freeLog z l))
            (V.path q).domain := fun z hz =>
          (analyticAt_cexp.comp (analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z hz) l))
            |>.differentiableAt.differentiableWithinAt
        have hzdom : (u : ℂ) + Complex.I * w ∈ (V.path q).domain :=
          V.path_domain q (first_le V q) j (mem_rangeOf hu hw)
        have e1 := iteratedDeriv_horizontal hdo hG w hzdom r
        have e2 := iteratedDeriv_vertical hdo hG u hzdom r
        have hU := isOpen_segOf (V := V) q j u
        have heq : EqOn (fun t : ℝ => Complex.exp ((V.path q).freeLog ((u : ℂ) + Complex.I * t) l))
            (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t)) (segOf V q j u) := by
          intro t ht
          simp only [vfun]
          rw [logarithm_free (mem_rangeOf hu ht)]
        have e3 := heq.iteratedDeriv_of_isOpen hU r hw
        have hnorm : ‖realJet r (fun t : ℝ =>
            Complex.exp ((V.path q).freeLog ((t : ℂ) + Complex.I * w) l)) u‖ =
            ‖iteratedDeriv r (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t)) w‖ := by
          rw [realJet_eq_iteratedDeriv, ← e3]
          try simp only at e1 e2
          rw [e1, e2, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        rw [hnorm]
        obtain ⟨h1, hv⟩ := H3 u hu' (F.freeNode l)
        set f := pathLog V q (F.freeNode l) u
        have hR : ∀ t ∈ segOf V q j u, (vfun V q true j (F.freeNode l) u t).re ≤ f + 1 := by
          intro t ht
          have := H14 u hu' (F.freeNode l) true j hj t ht
          have := le_abs_self ((vfun V q true j (F.freeNode l) u t).re - f)
          linarith
        have hM0 : 0 ≤ KV * f * plog PV f := by have := plog_nonneg h1 PV; positivity
        have hfa := free_arith (S := S) hKV hDF1 hDF h1
        have hbound : ‖iteratedDeriv r (fun t => Complex.exp (vfun V q true j (F.freeNode l) u t))
            w‖ ≤ Real.exp (f + 1) * ((S.factorial : ℝ) * 4 ^ S * (1 + KV * f * plog PV f) ^ S) := by
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · rw [iteratedDeriv_zero, Complex.norm_exp]
            have h5 : 1 ≤ (S.factorial : ℝ) * 4 ^ S * (1 + KV * f * plog PV f) ^ S := by
              have a2 : (1 : ℝ) ≤ S.factorial := by
                exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero S)
              have a3 : (1 : ℝ) ≤ 4 ^ S := one_le_pow₀ (by norm_num)
              have a4 : (1 : ℝ) ≤ (1 + KV * f * plog PV f) ^ S := one_le_pow₀ (by linarith)
              exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a3) a4
            have := Real.exp_le_exp.2 (hR w hw)
            have := Real.exp_pos (f + 1)
            nlinarith
          · exact ((hv true j hj).cexp hU (vfun_smooth true _ hu) hM0 hR) w hw r hr0
              (hr.trans hNS)
        refine hbound.trans (hfa.trans (Real.exp_le_exp.2 ?_))
        show CF * f ≤ C * f
        exact mul_le_mul_of_nonneg_right hCFC (by linarith)
      exceptional_error := fun p => expModulus (((PJ : ℝ) + 1) * (CL + 1) * DE p)
        (mul_nonneg hCe0 (hDE0 p).le) Real.exp Real.tendsto_exp_atTop
      exceptional := fun j hj p u hu => by
        set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
        have h : i.val + 1 < m := by simp only [i]; omega
        have hsucc : succNode i h = j := Fin.ext (by simp only [succNode, i]; omega)
        have hent : (V.path q).enteringExceptional j = entering V q i := by
          unfold FreePath.enteringExceptional
          split
          · rfl
          · contradiction
        rw [hent]
        obtain ⟨e0, f0, hlog⟩ := H6 u hu i h
        rw [hsucc] at f0 hlog
        obtain ⟨hfi1, hjt⟩ := H1 u hu i
        have hΛ := hjt 1 le_rfl (by omega)
        rw [iteratedDeriv_one] at hΛ
        have hΛ0 : 0 < deriv (pathLog V q i) u := H12 i u hu
        have hg0 : 0 ≤ pathLog V q i u - pathLog V q j u := by
          have := (H2 u hu i j (by rw [← hsucc]; exact succNode_lt i h)).1
          simp only [gapFun] at this; linarith
        have hx := exc_arith (P := PJ) hKJ hfi1 f0 ((le_abs_self _).trans hΛ) hΛ0.le
          (by simpa [gapFun] using hlog) (entering_ge q i) hCL hg0
        have hy := exc_err (p := p) hCe0 (hDE p) f0 (H8 u hu j)
        show Real.log (2 + deriv (pathLog V q i) u) ≤ C * entering V q i +
          ((PJ : ℝ) + 1) * (CL + 1) * DE p * Real.exp (-(Real.exp u / 2)) *
            Real.exp (pathLog V q j u) / (1 + pathLog V q j u) ^ p
        have he0 : 0 ≤ entering V q i := e0
        have : CE * entering V q i ≤ C * entering V q i := mul_le_mul_of_nonneg_right hCEC he0
        simp only [hCE] at this
        linarith
      exceptional_speed := fun j hj u hu hlt => by
        set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
        have h : i.val + 1 < m := by simp only [i]; omega
        have hent : (V.path q).enteringExceptional j = entering V q i := by
          unfold FreePath.enteringExceptional
          split
          · rfl
          · contradiction
        rw [hent] at hlt ⊢
        exact H7 u hu i h C hCSC hC1 hlt } (V.determination_defect (first_le V q) hS0)⟩⟩
  exact key

end Hilbert16.OneRateLayers.PathSupply.OnPath
