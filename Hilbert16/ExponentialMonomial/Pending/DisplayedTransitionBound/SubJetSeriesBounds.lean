import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.ExponentialRemainderData
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormLength
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderTermBound
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderWordFormula
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Sublist-jet bounds for products, exponentials and truncated Taylor series
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m d q : ℕ}

theorem list_sum_contDiffOn_local {ι : Type*} {L : List ι} {U : Set (ComplexSpace q)}
    (F : ι → ComplexSpace q → ℂ) (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map fun i => F i y).sum) U := by
  induction L with
  | nil => simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace q => (0 : ℂ)) U)
  | cons a L ih =>
      simpa only [List.map_cons, List.sum_cons] using
        (hF a List.mem_cons_self).add (ih fun i hi => hF i (List.mem_cons_of_mem a hi))

theorem list_prod_contDiffOn_local {ι : Type*} {L : List ι} {U : Set (ComplexSpace q)}
    (F : ι → ComplexSpace q → ℂ) (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map fun i => F i y).prod) U := by
  induction L with
  | nil => simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace q => (1 : ℂ)) U)
  | cons a L ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (hF a List.mem_cons_self).mul (ih fun i hi => hF i (List.mem_cons_of_mem a hi))

theorem subJetBound_sub {f g : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace q} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot q)} {A B : ℝ} (hfA : SubJetBound f x w A) (hgB : SubJetBound g x w B) :
    SubJetBound (fun y => f y - g y) x w (A + B) := fun v hv => by
  rw [independentJet_sub hU hf hg v hx]; exact (norm_sub_le _ _).trans (add_le_add (hfA v hv) (hgB v hv))

theorem subJetBound_list_sum_const {ι : Type*} {L : List ι} {F : ι → ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U) (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {K : ℝ} (_hK : 0 ≤ K)
    (hbound : ∀ i ∈ L, SubJetBound (F i) x w K) :
    SubJetBound (fun y => (L.map fun i => F i y).sum) x w ((L.length : ℝ) * K) := by
  refine (subJetBound_list_sum L hU hF hx (A := fun _ => K) hbound).mono (le_of_eq ?_)
  clear hbound hF; induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]; ring

theorem subJetBound_list_prod_const {ι : Type*} {L : List ι} {F : ι → ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U) (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ i ∈ L, SubJetBound (F i) x w M) :
    SubJetBound (fun y => (L.map fun i => F i y).prod) x w (((2 : ℝ) ^ w.length * M) ^ L.length) := by
  induction L with
  | nil => simpa using (subJetBound_const (1 : ℂ) x w)
  | cons a L ih =>
      have hmul := subJetBound_mul hU (hF a List.mem_cons_self)
        (list_prod_contDiffOn_local F fun i hi => hF i (List.mem_cons_of_mem a hi)) hx
        (hbound a List.mem_cons_self)
        (ih (fun i hi => hF i (List.mem_cons_of_mem a hi)) (fun i hi => hbound i (List.mem_cons_of_mem a hi)))
      have hconst : (2 : ℝ) ^ w.length * M * (((2 : ℝ) ^ w.length * M) ^ L.length) =
          ((2 : ℝ) ^ w.length * M) ^ (a :: L).length := by simp only [List.length_cons, pow_succ]; ring
      simpa only [List.map_cons, List.prod_cons, hconst] using hmul

theorem subJetBound_product_error {f g a b : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {A B D E : ℝ}
    (hga : SubJetBound g x w B) (haa : SubJetBound a x w A)
    (hfa : SubJetBound (fun y => f y - a y) x w D) (hgb : SubJetBound (fun y => g y - b y) x w E) :
    SubJetBound (fun y => f y * g y - a y * b y) x w ((2 : ℝ) ^ w.length * (D * B + A * E)) := by
  have hsum := subJetBound_add hU ((hf.sub ha).mul hg) (ha.mul (hg.sub hb)) hx
    (subJetBound_mul hU (hf.sub ha) hg hx hfa hga) (subJetBound_mul hU ha (hg.sub hb) hx haa hgb)
  have hdecomp : (fun y => f y * g y - a y * b y) = (fun y => (f y - a y) * g y + a y * (g y - b y)) := by
    funext y; ring
  rw [hdecomp]; exact hsum.mono (le_of_eq (by ring))

theorem subJetBound_list_prod_error {ι : Type*} {L : List ι}
    {F G : ι → ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hF : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (hG : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U)
    {x : ComplexSpace q} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot q)} {M E : ℝ} (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hFB : ∀ i ∈ L, SubJetBound (F i) x w M)
    (hGB : ∀ i ∈ L, SubJetBound (G i) x w M)
    (herr : ∀ i ∈ L, SubJetBound (fun y => F i y - G i y) x w E) :
    SubJetBound (fun y => (L.map fun i => F i y).prod - (L.map fun i => G i y).prod) x w
      ((L.length : ℝ) * ((2 : ℝ) ^ w.length * M) ^ L.length * E) := by
  induction L with
  | nil => simpa using (subJetBound_const (0 : ℂ) x w)
  | cons a L ih =>
      have hM0 : 0 ≤ M := by linarith
      have hstep := subJetBound_product_error hU
        (hF a List.mem_cons_self)
        (list_prod_contDiffOn_local F fun i hi => hF i (List.mem_cons_of_mem a hi))
        (hG a List.mem_cons_self)
        (list_prod_contDiffOn_local G fun i hi => hG i (List.mem_cons_of_mem a hi)) hx
        (subJetBound_list_prod_const hU (fun i hi => hF i (List.mem_cons_of_mem a hi)) hx hM0
          (fun i hi => hFB i (List.mem_cons_of_mem a hi)))
        (hGB a List.mem_cons_self)
        (herr a List.mem_cons_self)
        (ih (fun i hi => hF i (List.mem_cons_of_mem a hi))
          (fun i hi => hG i (List.mem_cons_of_mem a hi))
          (fun i hi => hFB i (List.mem_cons_of_mem a hi))
          (fun i hi => hGB i (List.mem_cons_of_mem a hi))
          (fun i hi => herr i (List.mem_cons_of_mem a hi)))
      simp only [List.map_cons, List.prod_cons]
      refine hstep.mono ?_
      have hpow_nonneg : 0 ≤ ((2 : ℝ) ^ w.length * M) ^ L.length := by positivity
      calc
        (2 : ℝ) ^ w.length * (E * ((2 : ℝ) ^ w.length * M) ^ L.length +
            M * ((L.length : ℝ) * ((2 : ℝ) ^ w.length * M) ^ L.length * E))
          = (2 : ℝ) ^ w.length * ((2 : ℝ) ^ w.length * M) ^ L.length * E +
              (L.length : ℝ) * ((2 : ℝ) ^ w.length * M) ^ (L.length + 1) * E := by
            rw [pow_succ]; ring
        _ ≤ ((2 : ℝ) ^ w.length * M) * ((2 : ℝ) ^ w.length * M) ^ L.length * E +
              (L.length : ℝ) * ((2 : ℝ) ^ w.length * M) ^ (L.length + 1) * E := by
            have h1 : (2 : ℝ) ^ w.length ≤ (2 : ℝ) ^ w.length * M :=
              le_mul_of_one_le_right (by positivity) hM
            exact add_le_add_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpow_nonneg) hE) _
        _ = ((a :: L).length : ℝ) * ((2 : ℝ) ^ w.length * M) ^ (a :: L).length * E := by
            simp only [List.length_cons, Nat.cast_succ, pow_succ]; ring

theorem subJetBound_exp_sub_taylor {f : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (N : ℕ) {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ_one : δ ≤ 1) (hjet : SubJetBound f x w δ) :
    SubJetBound (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x w
      ((w.length.factorial : ℝ) * δ ^ N * Real.exp δ) := by
  intro v hv
  rw [independentJet_exp_sub_taylor_word hU hf v N hx]
  let B : ℝ := δ ^ N * Real.exp δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hterm : ∀ p ∈ expJetForm v, ‖exponentialRemainderJetTerm N f p x‖ ≤ B := by
    intro p hp
    have hpShape := expJetForm_shape v p hp
    let values := p.2.map fun u => complexIndependentJet u f x
    have hvalues : ∀ a ∈ values, ‖a‖ ≤ δ := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      exact hjet u ((expJetForm_mem_sublist v p hp u hu).trans hv)
    have hbound := exponentialRemainderTerm_bound N p.1 (f x) values δ
      hδ hδ_one hjet.value_le hvalues
    have hbound' : ‖exponentialRemainderJetTerm N f p x‖ ≤ ‖p.1‖ * δ ^ N * Real.exp δ := by
      simpa [exponentialRemainderJetTerm, values] using hbound
    rw [hpShape.1] at hbound'
    simpa [B] using hbound'
  unfold exponentialRemainderJetEval
  have hlength : ((expJetForm v).length : ℝ) ≤ (w.length.factorial : ℝ) := by
    exact_mod_cast (expJetForm_length_le_factorial v).trans
      (Nat.factorial_le (List.Sublist.length_le hv))
  calc
    ‖((expJetForm v).map fun p => exponentialRemainderJetTerm N f p x).sum‖ ≤
        ((expJetForm v).length : ℝ) * B :=
      norm_listSum_le (expJetForm v) (fun p => exponentialRemainderJetTerm N f p x) B hterm
    _ ≤ (w.length.factorial : ℝ) * B := mul_le_mul_of_nonneg_right hlength hB
    _ = (w.length.factorial : ℝ) * δ ^ N * Real.exp δ := by dsimp [B]; ring

theorem subJetBound_exponential_difference
    {f g : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {B δ : ℝ}
    (hδ : 0 ≤ δ) (hδ_one : δ ≤ 1)
    (hbase : SubJetBound (fun y => Complex.exp (g y)) x w B)
    (herror : SubJetBound (fun y => f y - g y) x w δ) :
    SubJetBound (fun y => Complex.exp (f y) - Complex.exp (g y)) x w
      ((2 : ℝ) ^ w.length * B * (w.length.factorial : ℝ) * δ * Real.exp δ) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hexpg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (g y)) U := hexp.comp_contDiffOn hg
  have hexprem : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (f y - g y) - 1) U :=
    (hexp.comp_contDiffOn (hf.sub hg)).sub contDiffOn_const
  have hsmall : SubJetBound (fun y => Complex.exp (f y - g y) - 1) x w
      ((w.length.factorial : ℝ) * δ * Real.exp δ) := by
    simpa [exponentialTaylor_one, pow_one] using
      subJetBound_exp_sub_taylor hU (hf.sub hg) 1 hx hδ hδ_one herror
  have hmul := subJetBound_mul hU hexpg hexprem hx hbase hsmall
  have hfun : (fun y => Complex.exp (g y) * (Complex.exp (f y - g y) - 1)) =
      fun y => Complex.exp (f y) - Complex.exp (g y) := by
    funext y
    have hsplit : Complex.exp (f y) = Complex.exp (g y) * Complex.exp (f y - g y) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit]; ring
  rw [hfun] at hmul
  exact hmul.mono (le_of_eq (by ring))

theorem TaylorSeries.value_shift_local
    (v : TermValuation m d) (Z : ℂ) (a : ℝ) (S : TaylorSeries m d) :
    TaylorSeries.value v Z (TaylorSeries.shift a S) =
      TaylorSeries.weight Z a * TaylorSeries.value v Z S := by
  induction S with
  | nil => simp [TaylorSeries.shift, TaylorSeries.value]
  | cons p S ih =>
      simp only [TaylorSeries.shift, TaylorSeries.value, List.map_cons, List.sum_cons] at ih ⊢
      have hweight : TaylorSeries.weight Z (p.1 + a) =
          TaylorSeries.weight Z a * TaylorSeries.weight Z p.1 := by
        simp only [TaylorSeries.weight, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hweight, ih]; ring

theorem TaylorSeries.subJetBound_truncation
    (v : ComplexSpace q → TermValuation m d) (Z : ComplexSpace q → ℂ)
    (S : TaylorSeries m d) (M loss u C : ℝ) {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hsmooth : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hterms : ∀ p ∈ S, M ≤ p.1 →
      SubJetBound (fun y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)) x w
        (C * Real.exp (-(p.1 - loss) * u))) :
    SubJetBound (fun y => TaylorSeries.value (v y) (Z y) S -
        TaylorSeries.value (v y) (Z y) (TaylorSeries.truncate M S)) x w
      ((S.length : ℝ) * C * Real.exp (-(M - loss) * u)) := by
  let L := S.filter fun p => decide (¬ p.1 < M)
  let F : ℝ × TaylorTerm m d → ComplexSpace q → ℂ :=
    fun p y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)
  let K := C * Real.exp (-(M - loss) * u)
  have hK_nonneg : 0 ≤ K := mul_nonneg hC (Real.exp_pos _).le
  have hF_bound : ∀ p ∈ L, SubJetBound (F p) x w K := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hpS, hpFiltered⟩
    have hM : M ≤ p.1 := not_lt.mp (of_decide_eq_true hpFiltered)
    have hexp : Real.exp (-(p.1 - loss) * u) ≤ Real.exp (-(M - loss) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hu])
    exact (hterms p hpS hM).mono (mul_le_mul_of_nonneg_left hexp hC)
  have hsumBound := subJetBound_list_sum_const hU
    (fun p hp => hsmooth p (List.mem_filter.mp hp).1) hx hK_nonneg hF_bound
  have hlen : (L.length : ℝ) ≤ (S.length : ℝ) := by exact_mod_cast List.length_filter_le _ S
  have hfun : (fun y => TaylorSeries.value (v y) (Z y) S -
      TaylorSeries.value (v y) (Z y) (TaylorSeries.truncate M S)) =
      (fun y => (L.map fun p => F p y).sum) := by
    funext y
    have hsplit := TaylorSeries.value_truncate_add (v y) (Z y) M S
    dsimp [L, F, TaylorSeries.value] at hsplit ⊢
    rw [← hsplit]; ring
  rw [hfun]
  refine hsumBound.mono ?_
  calc
    (L.length : ℝ) * K ≤ (S.length : ℝ) * K := mul_le_mul_of_nonneg_right hlen hK_nonneg
    _ = (S.length : ℝ) * C * Real.exp (-(M - loss) * u) := by dsimp [K]; ring

theorem TaylorSeries.subJetBound_mulTrunc
    (v : ComplexSpace q → TermValuation m d) (Z : ComplexSpace q → ℂ)
    (S T : TaylorSeries m d) (M loss u C : ℝ)
    {f g : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => TaylorSeries.value (v y) (Z y) S) U)
    (hT : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => TaylorSeries.value (v y) (Z y) T) U)
    (hprod : ∀ p ∈ TaylorSeries.mul S T, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)) U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)} {A B D E : ℝ}
    (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hgB : SubJetBound g x w B)
    (hSA : SubJetBound (fun y => TaylorSeries.value (v y) (Z y) S) x w A)
    (hfS : SubJetBound (fun y => f y - TaylorSeries.value (v y) (Z y) S) x w D)
    (hgT : SubJetBound (fun y => g y - TaylorSeries.value (v y) (Z y) T) x w E)
    (homitted : ∀ p ∈ TaylorSeries.mul S T, M ≤ p.1 →
      SubJetBound (fun y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y)) x w
        (C * Real.exp (-(p.1 - loss) * u))) :
    SubJetBound (fun y => f y * g y -
        TaylorSeries.value (v y) (Z y) (TaylorSeries.mulTrunc M S T)) x w
      ((2 : ℝ) ^ w.length * (D * B + A * E) +
        ((TaylorSeries.mul S T).length : ℝ) * C * Real.exp (-(M - loss) * u)) := by
  let a := fun y => TaylorSeries.value (v y) (Z y) S
  let b := fun y => TaylorSeries.value (v y) (Z y) T
  let trunc := fun y => TaylorSeries.value (v y) (Z y) (TaylorSeries.mulTrunc M S T)
  have hproductBound := subJetBound_product_error hU hf hg hS hT hx hgB hSA hfS hgT
  have htruncSmooth : ContDiffOn ℝ (⊤ : ℕ∞) trunc U :=
    list_sum_contDiffOn_local
      (fun (p : ℝ × TaylorTerm m d) y => TaylorSeries.weight (Z y) p.1 * p.2.value (v y))
      (fun p hp => hprod p (List.mem_filter.mp hp).1)
  have htruncBound := TaylorSeries.subJetBound_truncation v Z (TaylorSeries.mul S T)
    M loss u C hU hprod hx hu hC homitted
  have hab (y : ComplexSpace q) :
      a y * b y = TaylorSeries.value (v y) (Z y) (TaylorSeries.mul S T) :=
    (TaylorSeries.value_mul (v y) (Z y) S T).symm
  have hsecondBound : SubJetBound (fun y => a y * b y - trunc y) x w
      (((TaylorSeries.mul S T).length : ℝ) * C * Real.exp (-(M - loss) * u)) := by
    have hEq : (fun y => a y * b y - trunc y) =
        fun y => TaylorSeries.value (v y) (Z y) (TaylorSeries.mul S T) - trunc y := by
      funext y; rw [hab y]
    rw [hEq]; exact htruncBound
  have hsum := subJetBound_add hU ((hf.mul hg).sub (hS.mul hT))
    ((hS.mul hT).sub htruncSmooth) hx hproductBound hsecondBound
  have hfun : (fun y => f y * g y - a y * b y + (a y * b y - trunc y)) =
      fun y => f y * g y - trunc y := by funext y; ring
  rw [hfun] at hsum
  exact hsum

end Hilbert16.ExponentialMonomial
