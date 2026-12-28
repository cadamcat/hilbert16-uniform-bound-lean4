import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ProductColumns
import Hilbert16.OwningSymbols.Pending.ProductGrowth
import Hilbert16.OwningSymbols.Pending.ProductOccurrences
import Hilbert16.OwningSymbols.Pending.SourceLossCut
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.JetProduct
/-!
# Label bounds of product tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.IndependentDerivatives
open private rootPair_mem_prodFiber from Hilbert16.OwningSymbols.Pending.ProductGrowth
open Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem detScale_re_ge_one {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) {B : ℕ} (hB : G.bufferPower ≤ B)
    (hf : ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ B ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  set f := P.referenceLog j z.re
  have hf1 : 1 < f := G.reference_positive sign j j z.re hz.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have honef : (1 : ℝ) ≤ f := hf1.le
  have hbuf := G.retained_buffer sign j j z (le_refl j) hz
  have hfact : (0 : ℝ) < (Nat.factorial (B + 1) : ℝ) := by positivity
  have hfac := Real.pow_div_factorial_le_exp f hf0.le (B + 1)
  have hpow : f ^ (B + 1) = f * f ^ B := by ring
  have hexp_ge : f * f ^ B / (Nat.factorial (B + 1) : ℝ) ≤ Real.exp f := by
    rw [← hpow]; exact hfac
  have htwo : (2 : ℝ) ^ B * f ^ B ≤ f * f ^ B / (Nat.factorial (B + 1) : ℝ) := by
    have hco : (Nat.factorial (B + 1) : ℝ) * (2 : ℝ) ^ B ≤ f := hf
    have hfB : 0 ≤ f ^ B := by positivity
    calc (2 : ℝ) ^ B * f ^ B
        = ((Nat.factorial (B + 1) : ℝ) * (2 : ℝ) ^ B) * f ^ B /
            (Nat.factorial (B + 1) : ℝ) := by field_simp
      _ ≤ f * f ^ B / (Nat.factorial (B + 1) : ℝ) := by
          gcongr
  have hden : (2 : ℝ) ^ B * f ^ B ≤ Real.exp f := htwo.trans hexp_ge
  have h1f : 1 + f ≤ 2 * f := by linarith
  have hbase : (1 : ℝ) ≤ 1 + f := by linarith
  have hpow1 : (1 + f) ^ G.bufferPower ≤ (1 + f) ^ B := pow_le_pow_right₀ hbase hB
  have hpow2 : (1 + f) ^ B ≤ (2 * f) ^ B :=
    pow_le_pow_left₀ (by linarith) h1f B
  have hmul : (2 * f) ^ B = (2 : ℝ) ^ B * f ^ B := mul_pow _ _ _
  have hdiv : 1 ≤ Real.exp f / (1 + f) ^ G.bufferPower := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (1 + f) ^ G.bufferPower ≤ (1 + f) ^ B := hpow1
      _ ≤ (2 * f) ^ B := hpow2
      _ = (2 : ℝ) ^ B * f ^ B := hmul
      _ ≤ Real.exp f := hden
  calc (1 : ℝ) ≤ P.scale j z.re / (1 + f) ^ G.bufferPower := by
        rw [show P.scale j z.re = Real.exp f from rfl]
        exact hdiv
    _ ≤ ((G.determination sign j).scale j z).re := hbuf

private theorem enteringExceptional_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  by_cases hj : 0 < j.val
  · simp only [hj, dite_true]
    unfold FreePath.exceptional
    cases hanc : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => norm_num
    | some x =>
      have hx : 0 < x := P.uncapped_positive _ _ hanc
      exact Real.log_nonneg (by linarith)
  · simp [hj]

private theorem norm_le_exp_logPlus (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖))]
  exact le_max_right 1 ‖z‖

private theorem ready_of_superset {m k : ℕ} {F : FlagSignature m k}
    {H H' : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hsub : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) (h : H'.Ready P u) :
    H.Ready P u :=
  fun e he => h e (hsub e he)

private theorem joinIndex_earlier {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {j j' : Fin m}
    {M : SourceMechanism C j} (h : M.joinIndex = some j') : j' < j := by
  cases M with
  | cutoff rule node earlier dependent child cosine later =>
    simp [SourceMechanism.joinIndex] at h
  | join node earlier =>
    simp only [SourceMechanism.joinIndex, Option.some.injEq] at h
    subst h
    exact earlier

private theorem packetTest_input_differentiableAt {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℝ T.input z := by
  have ho : DifferentiableAt ℝ T.ordinary.value z :=
    (T.ordinary.holomorphic z (T.room_ordinary_range hz).1).differentiableAt.restrictScalars ℝ
  have hf : DifferentiableAt ℝ T.path.freeLog z :=
    (T.path.freeLog_analytic z (T.geometry.path_domain sign j hz)).differentiableAt.restrictScalars ℝ
  rw [differentiableAt_pi] at ho hf ⊢
  intro idx
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
  · simpa only [PacketTest.input, Fin.append_left] using ho i
  · have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
      analyticAt_cexp.differentiableAt.restrictScalars ℝ
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using hexp.comp z (hf i)

private theorem liftedEvaluation_jet_differentiableAt {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {Tag : Type} {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (j : Fin m) {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (V : LiftedEvaluation g D T.input) (hopen : IsOpen D)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (hdom : z ∈ D)
    (word : List (ComplexDerivativeSlot (n + k))) :
    DifferentiableAt ℝ (V.jet word) z := by
  obtain ⟨Wset, r, hWopen, hzW, _, hrep⟩ := V.locally_represented z hdom
  have heq : V.jet word =ᶠ[𝓝 z]
      (fun w => complexIndependentJet word (g.value r) (T.input w)) := by
    filter_upwards [(hWopen.inter hopen).mem_nhds ⟨hzW, hdom⟩]
      with w hw
    exact (hrep w hw).2 word
  have hdiff_jet : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (T.input z) :=
    smooth_jets_differentiable (g.value r) (g.domain r) (g.domain_open r) (g.smooth r)
      word (T.input z) (hrep z ⟨hzW, hdom⟩).1
  exact (hdiff_jet.comp z (packetTest_input_differentiableAt T sign j hz)).congr_of_eventuallyEq heq

private noncomputable def pathDefectAt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

private theorem pathDefectAt_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    pathDefectAt f z = pathDefectAt g z := by
  simp only [pathDefectAt, h.fderiv_eq]

private theorem pathDefectAt_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectAt (fun w => f w + g w) z = pathDefectAt f z + pathDefectAt g z := by
  have hfd : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    fderiv_add hf hg
  simp only [pathDefectAt, hfd, add_apply]
  ring

private theorem pathDefectAt_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectAt (fun w => f w * g w) z =
      pathDefectAt f z * g z + f z * pathDefectAt g z := by
  have hfd : fderiv ℝ (fun w => f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z := fderiv_mul hf hg
  simp only [pathDefectAt, hfd, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem differentiableAt_list_sum {α : Type} (L : List α) (F : α → ℂ → ℂ) {z : ℂ}
    (hdiff : ∀ s ∈ L, DifferentiableAt ℝ (F s) z) :
    DifferentiableAt ℝ (fun w => (L.map (fun s => F s w)).sum) z := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hdiff hd List.mem_cons_self).add
      (ih (fun s hs => hdiff s (List.mem_cons_of_mem hd hs)))

private theorem pathDefectAt_list {α : Type} (L : List α) (F : α → ℂ → ℂ) {z : ℂ}
    (hdiff : ∀ s ∈ L, DifferentiableAt ℝ (F s) z) :
    pathDefectAt (fun w => (L.map (fun s => F s w)).sum) z =
      (L.map (fun s => pathDefectAt (F s) z)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simp [pathDefectAt]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [pathDefectAt_add (hdiff hd List.mem_cons_self)
        (differentiableAt_list_sum tl F (fun s hs => hdiff s (List.mem_cons_of_mem hd hs))),
      ih (fun s hs => hdiff s (List.mem_cons_of_mem hd hs))]

private theorem pathDefectAt_list_mul {α : Type} (L : List α) (F G : α → ℂ → ℂ) {z : ℂ}
    (hF : ∀ s ∈ L, DifferentiableAt ℝ (F s) z)
    (hG : ∀ s ∈ L, DifferentiableAt ℝ (G s) z) :
    pathDefectAt (fun w => (L.map (fun s => F s w * G s w)).sum) z =
      (L.map (fun s => pathDefectAt (F s) z * G s z + F s z * pathDefectAt (G s) z)).sum := by
  have hmul : ∀ s ∈ L, pathDefectAt (fun w => F s w * G s w) z =
      pathDefectAt (F s) z * G s z + F s z * pathDefectAt (G s) z :=
    fun s hs => pathDefectAt_mul (hF s hs) (hG s hs)
  have hdiff : ∀ s ∈ L, DifferentiableAt ℝ (fun w => F s w * G s w) z :=
    fun s hs => (hF s hs).mul (hG s hs)
  rw [pathDefectAt_list L (fun s w => F s w * G s w) hdiff]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro s hs
  exact hmul s hs

private theorem pathDefectAt_finset {α : Type} [DecidableEq α] (S : Finset α) (F : α → ℂ → ℂ)
    {z : ℂ} (hdiff : ∀ a ∈ S, DifferentiableAt ℝ (F a) z) :
    pathDefectAt (fun w => ∑ a ∈ S, F a w) z = ∑ a ∈ S, pathDefectAt (F a) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [pathDefectAt]
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (F a) z := hdiff a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun w => ∑ x ∈ s, F x w) z :=
      DifferentiableAt.fun_sum (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))
    have hcongr : (fun w => ∑ x ∈ insert a s, F x w) =ᶠ[𝓝 z]
        (fun w => F a w + ∑ x ∈ s, F x w) :=
      Filter.Eventually.of_forall (fun w => Finset.sum_insert ha)
    rw [pathDefectAt_congr hcongr, pathDefectAt_add ha_diff hs_diff,
      ih (fun x hx => hdiff x (Finset.mem_insert_of_mem hx)),
      Finset.sum_insert ha]

private theorem list_defect_factor {α : Type} (L : List α) (aT aF b : α → ℂ) :
    (L.map fun s => aT s * b s).sum - Complex.I * (L.map fun s => aF s * b s).sum =
      (L.map fun s => (aT s - Complex.I * aF s) * b s).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc aT s * b s + (L.map fun t => aT t * b t).sum -
          Complex.I * (aF s * b s + (L.map fun t => aF t * b t).sum)
        = (aT s - Complex.I * aF s) * b s +
          ((L.map fun t => aT t * b t).sum -
            Complex.I * (L.map fun t => aF t * b t).sum) := by ring
      _ = (aT s - Complex.I * aF s) * b s +
          (L.map fun t => (aT t - Complex.I * aF t) * b t).sum := by rw [ih]

private theorem list_defect_factor_right {α : Type} (L : List α) (a bT bF : α → ℂ) :
    (L.map fun s => a s * bT s).sum - Complex.I * (L.map fun s => a s * bF s).sum =
      (L.map fun s => a s * (bT s - Complex.I * bF s)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc a s * bT s + (L.map fun t => a t * bT t).sum -
          Complex.I * (a s * bF s + (L.map fun t => a t * bF t).sum)
        = a s * (bT s - Complex.I * bF s) +
          ((L.map fun t => a t * bT t).sum -
            Complex.I * (L.map fun t => a t * bF t).sum) := by ring
      _ = a s * (bT s - Complex.I * bF s) +
          (L.map fun t => a t * (bT t - Complex.I * bF t)).sum := by rw [ih]

private theorem wordSplits_independent_defect {d : ℕ}
    (J₁ J₂ : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) (m₀ : Fin d) :
    ((wordSplits ((m₀, true) :: word)).map fun s => J₁ s.1 * J₂ s.2).sum -
        Complex.I * ((wordSplits ((m₀, false) :: word)).map fun s => J₁ s.1 * J₂ s.2).sum =
      ((wordSplits word).map fun s =>
        (J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1)) * J₂ s.2 +
          J₁ s.1 * (J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2))).sum := by
  simp only [wordSplits, List.map_append, List.sum_append, List.map_map]
  have hcongr {β : Type} (g : β → List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
      (L : List β) :
      (L.map ((fun s => J₁ s.1 * J₂ s.2) ∘ g)) =
        L.map fun s => J₁ (g s).1 * J₂ (g s).2 := by
    refine List.map_congr_left ?_
    intro s _
    rfl
  simp_rw [hcongr]
  have hleft := list_defect_factor (wordSplits word)
    (fun s => J₁ ((m₀, true) :: s.1)) (fun s => J₁ ((m₀, false) :: s.1)) (fun s => J₂ s.2)
  have hright := list_defect_factor_right (wordSplits word)
    (fun s => J₁ s.1) (fun s => J₂ ((m₀, true) :: s.2)) (fun s => J₂ ((m₀, false) :: s.2))
  have hsplit :
      ((wordSplits word).map fun s =>
          (J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1)) * J₂ s.2).sum +
        ((wordSplits word).map fun s =>
          J₁ s.1 * (J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2))).sum =
      ((wordSplits word).map fun s =>
        (J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1)) * J₂ s.2 +
          J₁ s.1 * (J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2))).sum := by
    induction wordSplits word with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      ring
  calc ((wordSplits word).map fun s => J₁ ((m₀, true) :: s.1) * J₂ s.2).sum +
          ((wordSplits word).map fun s => J₁ s.1 * J₂ ((m₀, true) :: s.2)).sum -
        Complex.I * (((wordSplits word).map fun s => J₁ ((m₀, false) :: s.1) * J₂ s.2).sum +
          ((wordSplits word).map fun s => J₁ s.1 * J₂ ((m₀, false) :: s.2)).sum)
      = (((wordSplits word).map fun s => J₁ ((m₀, true) :: s.1) * J₂ s.2).sum -
          Complex.I * ((wordSplits word).map fun s => J₁ ((m₀, false) :: s.1) * J₂ s.2).sum) +
        (((wordSplits word).map fun s => J₁ s.1 * J₂ ((m₀, true) :: s.2)).sum -
          Complex.I * ((wordSplits word).map fun s => J₁ s.1 * J₂ ((m₀, false) :: s.2)).sum) := by
        ring
    _ = ((wordSplits word).map fun s =>
          (J₁ ((m₀, true) :: s.1) - Complex.I * J₁ ((m₀, false) :: s.1)) * J₂ s.2).sum +
        ((wordSplits word).map fun s =>
          J₁ s.1 * (J₂ ((m₀, true) :: s.2) - Complex.I * J₂ ((m₀, false) :: s.2))).sum := by
        rw [hleft, hright]
    _ = _ := hsplit

private theorem fin_sum_map {α : Type} (l : List α) (f : α → ℂ) :
    ∑ q : Fin l.length, f (l.get q) = (l.map f).sum := by
  simp [List.get_eq_getElem]

private theorem sum_map_append {α : Type} (l₁ l₂ : List α) (f : α → ℂ) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  simp [List.map_append, List.sum_append]

private theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem length_flatMap_le {α β : Type} (l : List α) (g : α → List β) {N : ℕ}
    (h : ∀ a ∈ l, (g a).length ≤ N) : (l.flatMap g).length ≤ l.length * N := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (g a).length ≤ N := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    calc
      (g a).length + (List.flatMap g t).length
        ≤ N + t.length * N := Nat.add_le_add ha ht
      _ = (t.length + 1) * N := by
        rw [Nat.add_comm, ← Nat.succ_mul]

private theorem ofFn_value_sum {n : ℕ} (v : Fin n → ℂ) (c : ℂ) :
    (List.ofFn fun i => v i * c).sum = (∑ i : Fin n, v i) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ]
    have htail := ih (fun i => v i.succ)
    rw [htail, add_mul]

private def scaleThreshold (B : ℕ) : ℝ :=
  ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ B

open Hilbert16.Retest

private theorem smooth_listSum {d : ℕ} {ι : Type} (L : List ι) (f : ι → ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map (fun i => f i x)).sum) U := by
  induction L with
  | nil => simpa using (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    simpa using (hf i List.mem_cons_self).add ht

private theorem fderiv_listSum_apply {d : ℕ} {ι : Type} (L : List ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) {x : ComplexSpace d} (hx : x ∈ U)
    (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map (fun i => f i y)).sum) x v =
      (L.map (fun i => fderiv ℝ (f i) x v)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
      fun j hj => hf j (List.mem_cons_of_mem i hj)
    have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    have hdt := ((smooth_listSum L f U ht).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (fun y => f i y + (L.map (fun j => f j y)).sum) x v = _
    rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
    rfl

private theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have hfun : complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
      funext y
      exact ih y
    simp [complexIndependentJet, hfun]

private theorem independentJet_add {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + g y) x =
      complexIndependentJet word f x + complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have he : complexIndependentJet word (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => complexIndependentJet word f y + complexIndependentJet word g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((independentJet_smooth hU hf word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (complexIndependentJet word (fun y => f y + g y)) x _ = _
    rw [he.fderiv_eq, fderiv_fun_add hdf hdg, add_apply]
    rfl

private theorem independentJet_mul {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y * g y) x =
      ((derivativePartitions word).map
        (fun p => complexIndependentJet p.1 f x * complexIndependentJet p.2 g x)).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, derivativePartitions]
  | cons slot word ih =>
    have hlocal : complexIndependentJet word (fun y => f y * g y) =ᶠ[𝓝 x]
        (fun y => ((derivativePartitions word).map
          (fun p => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)).sum) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hsmooth (p : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d)) :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) U :=
      (independentJet_smooth hU hf p.1).mul (independentJet_smooth hU hg p.2)
    change fderiv ℝ (complexIndependentJet word (fun y => f y * g y)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    rw [hlocal.fderiv_eq]
    rw [fderiv_listSum_apply (derivativePartitions word) _ hU (fun p _ => hsmooth p) hx]
    simp only [derivativePartitions, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    have hdf := ((independentJet_smooth hU hf p.1).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg p.2).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_mul hdf hdg]
    simp only [Function.comp_def, complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
    ring

private theorem smooth_multiset_sum {d : ℕ} {ι : Type} (m : Multiset ι)
    (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hf : ∀ i ∈ m, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (m.map (fun i => f i y)).sum) U := by
  induction m using Multiset.induction with
  | empty => simpa using (contDiffOn_const (c := (0 : ℂ)))
  | cons a s ih =>
    have hs := ih (fun i hi => hf i (Multiset.mem_cons_of_mem hi))
    have hfun : (fun y => ((a ::ₘ s).map (fun i => f i y)).sum) =
        fun y => f a y + (s.map (fun i => f i y)).sum := by
      funext y
      simp [Multiset.map_cons, Multiset.sum_cons]
    rw [hfun]
    exact (hf a (Multiset.mem_cons_self _ _)).add hs

private theorem complexIndependentJet_multiset_sum {d : ℕ} {ι : Type} (m : Multiset ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ m, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => (m.map (fun i => f i y)).sum) x =
      (m.map (fun i => complexIndependentJet word (f i) x)).sum := by
  induction m using Multiset.induction with
  | empty =>
    simp [complexIndependentJet_zero]
  | cons a s ih =>
    have hsmooth := smooth_multiset_sum s f U (fun i hi => hf i (Multiset.mem_cons_of_mem hi))
    have hfun : (fun y => ((a ::ₘ s).map (fun i => f i y)).sum) =
        fun y => f a y + (s.map (fun i => f i y)).sum := by
      funext y
      simp [Multiset.map_cons, Multiset.sum_cons]
    rw [hfun, independentJet_add hU (hf a (Multiset.mem_cons_self _ _)) hsmooth word hx,
      ih (fun i hi => hf i (Multiset.mem_cons_of_mem hi))]
    simp [Multiset.map_cons, Multiset.sum_cons]

private theorem complexIndependentJet_finset_sum {d : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, complexIndependentJet word (f i) x := by
  have hf' : ∀ i ∈ s.val, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U := fun i hi => hf i (by simpa using hi)
  exact complexIndependentJet_multiset_sum s.val f hU hf' word hx

private theorem liftedEvaluation_jet_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

private theorem liftedEvaluation_lift_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by
  cases h
  rfl

/-- At the product root the jet is the Leibniz expansion of the two factor jets. -/
private theorem root_jet_eq
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩) :
    (Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word z =
      ((derivativePartitions word).map fun s =>
        (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z *
          (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z).sum := by
  let F := V₁.raw sign ⟨p.castSucc, π⟩
  let G := V₂.raw sign ⟨p.castSucc, π'⟩
  have hraw : (productAtlas hN₁ hN₂).raw sign ⟨p.castSucc, π + π'⟩ = liftedMul F G :=
    (productAtlas_spec hN₁ hN₂).2.1 sign
  let E0 := Lp.raw sign ⟨p.castSucc, π + π'⟩
  let E1 : LiftedEvaluation (liftedMul F G) (Lp.domain sign ⟨p.castSucc, π + π'⟩) T.input :=
    hraw ▸ E0
  have hjet : E1.jet = E0.jet := liftedEvaluation_jet_cast hraw E0
  have hlift : E1.lift = E0.lift := liftedEvaluation_lift_cast hraw E0
  obtain ⟨Wc, r, _hW, hWz, htag, hlocal⟩ := E1.locally_represented z hz
  have hx : T.input z ∈ (liftedMul F G).domain r := (hlocal z ⟨hWz, hz⟩).1
  have hopen : IsOpen ((liftedMul F G).domain r) := (liftedMul F G).domain_open r
  have hsmoothF : ContDiffOn ℝ (⊤ : ℕ∞) (F.value r.repF) ((liftedMul F G).domain r) :=
    (F.smooth r.repF).mono Set.inter_subset_left
  have hsmoothG : ContDiffOn ℝ (⊤ : ℕ∞) (G.value r.repG) ((liftedMul F G).domain r) :=
    (G.smooth r.repG).mono Set.inter_subset_right
  have hmul := independentJet_mul hopen hsmoothF hsmoothG word hx
  have hrise : r.lift = E1.lift := htag
  have htagF : F.tag r.repF = (L₁.raw sign ⟨p.castSucc, π⟩).lift := by
    calc F.tag r.repF = r.lift := r.coherentF
      _ = E1.lift := hrise
      _ = E0.lift := hlift
      _ = Ev.lift sign p := Lp.lift sign p (π + π')
      _ = (L₁.raw sign ⟨p.castSucc, π⟩).lift := (L₁.lift sign p π).symm
  have htagG : G.tag r.repG = (L₂.raw sign ⟨p.castSucc, π'⟩).lift := by
    calc G.tag r.repG = r.lift := r.coherentG
      _ = E1.lift := hrise
      _ = E0.lift := hlift
      _ = Ev.lift sign p := Lp.lift sign p (π + π')
      _ = (L₂.raw sign ⟨p.castSucc, π'⟩).lift := (L₂.lift sign p π').symm
  have hfac := hL.1 sign z hz
  let rF : RepresentativeAt F (L₁.raw sign ⟨p.castSucc, π⟩).lift (T.input z) :=
    ⟨r.repF, hx.1, htagF⟩
  let rG : RepresentativeAt G (L₂.raw sign ⟨p.castSucc, π'⟩).lift (T.input z) :=
    ⟨r.repG, hx.2, htagG⟩
  have h1 (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s (F.value r.repF) (T.input z) =
        (L₁.raw sign ⟨p.castSucc, π⟩).jet s z :=
    (evaluation_jet_at_representative (L₁.raw sign ⟨p.castSucc, π⟩) hfac.1 rF s).symm
  have h2 (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s (G.value r.repG) (T.input z) =
        (L₂.raw sign ⟨p.castSucc, π'⟩).jet s z :=
    (evaluation_jet_at_representative (L₂.raw sign ⟨p.castSucc, π'⟩) hfac.2 rG s).symm
  rw [← hjet]
  rw [(hlocal z ⟨hWz, hz⟩).2 word]
  have hident : (liftedMul F G).value r = fun y => F.value r.repF y * G.value r.repG y := rfl
  rw [hident, hmul]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s _
  rw [h1 s.1, h2 s.2]

/-- Off the product root the jet is the sum, over the raw fiber, of the Leibniz
expansions of the factor jets. -/
private theorem fiber_jet_eq_all
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨d, μ⟩) :
    (Lp.raw sign ⟨d, μ⟩).jet word z =
      ∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
        ((derivativePartitions word).map fun s =>
          (L₁.raw sign ⟨d, q.val.1⟩).jet s.1 z *
            (L₂.raw sign ⟨d, q.val.2⟩).jet s.2 z).sum := by
  let A := V₁.coefficientFamily
  let B := V₂.coefficientFamily
  let ι := RawProductIndex A B sign d μ
  have hraw : (productAtlas hN₁ hN₂).raw sign ⟨d, μ⟩ =
      liftedRawProduct A B sign d μ :=
    (productAtlas_spec hN₁ hN₂).2.2 sign d μ hne
  let E0 := Lp.raw sign ⟨d, μ⟩
  let E1 : LiftedEvaluation (liftedRawProduct A B sign d μ)
      (Lp.domain sign ⟨d, μ⟩) T.input := hraw ▸ E0
  have hjet : E1.jet = E0.jet := liftedEvaluation_jet_cast hraw E0
  have hlift : E1.lift = E0.lift := liftedEvaluation_lift_cast hraw E0
  obtain ⟨Wc, r, _hW, hWz, htag, hlocal⟩ := E1.locally_represented z hz
  have hx : T.input z ∈ (liftedRawProduct A B sign d μ).domain r :=
    (hlocal z ⟨hWz, hz⟩).1
  have hopen : IsOpen ((liftedRawProduct A B sign d μ).domain r) :=
    (liftedRawProduct A B sign d μ).domain_open r
  have hrise : r.lift = E1.lift := htag
  let f : ι → ComplexSpace (n + k) → ℂ := fun p y =>
    (A.raw sign ⟨d, p.val.1⟩).value (r.left p) y *
      (B.raw sign ⟨d, p.val.2⟩).value (r.right p) y
  have hsmooth : ∀ p : ι, ContDiffOn ℝ (⊤ : ℕ∞) (f p)
      ((liftedRawProduct A B sign d μ).domain r) := by
    intro p
    exact (((A.raw sign ⟨d, p.val.1⟩).smooth (r.left p)).mono
      (fun x hxmem => ((r.mem_domain x).mp hxmem p).1)).mul
      (((B.raw sign ⟨d, p.val.2⟩).smooth (r.right p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).2))
  have hsumjet := complexIndependentJet_finset_sum (Finset.univ : Finset ι) f hopen
    (fun p _ => hsmooth p) word hx
  have hmul (p : ι) : complexIndependentJet word (f p) (T.input z) =
      ((derivativePartitions word).map fun s =>
        complexIndependentJet s.1 ((A.raw sign ⟨d, p.val.1⟩).value (r.left p))
          (T.input z) *
        complexIndependentJet s.2 ((B.raw sign ⟨d, p.val.2⟩).value (r.right p))
          (T.input z)).sum :=
    independentJet_mul hopen
      (((A.raw sign ⟨d, p.val.1⟩).smooth (r.left p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).1))
      (((B.raw sign ⟨d, p.val.2⟩).smooth (r.right p)).mono
        (fun x hxmem => ((r.mem_domain x).mp hxmem p).2))
      word hx
  have h1 (p : ι) (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s ((A.raw sign ⟨d, p.val.1⟩).value (r.left p))
        (T.input z) = (L₁.raw sign ⟨d, p.val.1⟩).jet s z := by
    have hfac := (hL.2.1 sign d μ hne z hz) p.val p.property
    have htag1 : (A.raw sign ⟨d, p.val.1⟩).tag (r.left p) =
        (L₁.raw sign ⟨d, p.val.1⟩).lift := by
      have hE0 : E0.lift = (L₁.raw sign ⟨d, p.val.1⟩).lift := by
        by_cases hd : d = Fin.last m
        · subst hd
          rw [show E0.lift = Ev.terminalLift sign from Lp.terminal_lift sign μ,
            show (L₁.raw sign ⟨Fin.last m, p.val.1⟩).lift = Ev.terminalLift sign from
              L₁.terminal_lift sign p.val.1]
        · obtain ⟨j, rfl⟩ : ∃ j : Fin m, j.castSucc = d :=
            ⟨⟨d.val, by have := d.isLt; have : d.val ≠ m := fun h => hd (Fin.ext h); omega⟩,
              Fin.ext rfl⟩
          rw [show E0.lift = Ev.lift sign j from Lp.lift sign j μ,
            show (L₁.raw sign ⟨j.castSucc, p.val.1⟩).lift = Ev.lift sign j from
              L₁.lift sign j p.val.1]
      calc (A.raw sign ⟨d, p.val.1⟩).tag (r.left p) = r.lift := r.left_lift p
        _ = E1.lift := hrise
        _ = E0.lift := hlift
        _ = (L₁.raw sign ⟨d, p.val.1⟩).lift := hE0
    exact (evaluation_jet_at_representative (L₁.raw sign ⟨d, p.val.1⟩) hfac.1
      ⟨r.left p, ((r.mem_domain (T.input z)).mp hx p).1, htag1⟩ s).symm
  have h2 (p : ι) (s : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet s ((B.raw sign ⟨d, p.val.2⟩).value (r.right p))
        (T.input z) = (L₂.raw sign ⟨d, p.val.2⟩).jet s z := by
    have hfac := (hL.2.1 sign d μ hne z hz) p.val p.property
    have htag2 : (B.raw sign ⟨d, p.val.2⟩).tag (r.right p) =
        (L₂.raw sign ⟨d, p.val.2⟩).lift := by
      have hE0 : E0.lift = (L₂.raw sign ⟨d, p.val.2⟩).lift := by
        by_cases hd : d = Fin.last m
        · subst hd
          rw [show E0.lift = Ev.terminalLift sign from Lp.terminal_lift sign μ,
            show (L₂.raw sign ⟨Fin.last m, p.val.2⟩).lift = Ev.terminalLift sign from
              L₂.terminal_lift sign p.val.2]
        · obtain ⟨j, rfl⟩ : ∃ j : Fin m, j.castSucc = d :=
            ⟨⟨d.val, by have := d.isLt; have : d.val ≠ m := fun h => hd (Fin.ext h); omega⟩,
              Fin.ext rfl⟩
          rw [show E0.lift = Ev.lift sign j from Lp.lift sign j μ,
            show (L₂.raw sign ⟨j.castSucc, p.val.2⟩).lift = Ev.lift sign j from
              L₂.lift sign j p.val.2]
      calc (B.raw sign ⟨d, p.val.2⟩).tag (r.right p) = r.lift := r.right_lift p
        _ = E1.lift := hrise
        _ = E0.lift := hlift
        _ = (L₂.raw sign ⟨d, p.val.2⟩).lift := hE0
    exact (evaluation_jet_at_representative (L₂.raw sign ⟨d, p.val.2⟩) hfac.2
      ⟨r.right p, ((r.mem_domain (T.input z)).mp hx p).2, htag2⟩ s).symm
  rw [← hjet]
  rw [(hlocal z ⟨hWz, hz⟩).2 word]
  have hident : (liftedRawProduct A B sign d μ).value r =
      fun y => ∑ p : ι, f p y := rfl
  rw [hident]
  have hsumjet' : complexIndependentJet word (fun y => ∑ p : ι, f p y) (T.input z) =
      ∑ p : ι, complexIndependentJet word (f p) (T.input z) := by
    simpa using hsumjet
  rw [hsumjet']
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [hmul p]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro s _
  rw [h1 p s.1, h2 p s.2]

private theorem logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

private theorem logPlusNorm_mul_le (a b : ℂ) :
    logPlusNorm (a * b) ≤ logPlusNorm a + logPlusNorm b := by
  have hsum : 0 ≤ logPlusNorm a + logPlusNorm b :=
    add_nonneg (logPlusNorm_nonneg a) (logPlusNorm_nonneg b)
  have hab : ‖a * b‖ ≤ Real.exp (logPlusNorm a + logPlusNorm b) := by
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (norm_le_exp_logPlus a) (norm_le_exp_logPlus b)
      (norm_nonneg _) (Real.exp_nonneg _)
  have hone : (1 : ℝ) ≤ Real.exp (logPlusNorm a + logPlusNorm b) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hsum
  rw [logPlusNorm]
  have hmax : max 1 ‖a * b‖ ≤ Real.exp (logPlusNorm a + logPlusNorm b) :=
    max_le hone hab
  have hpos : (0 : ℝ) < max 1 ‖a * b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (Real.log_le_log hpos hmax).trans_eq (Real.log_exp _)

private theorem logPlusNorm_of_norm_le {z : ℂ} {N B : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hz : ‖z‖ ≤ N * Real.exp B) :
    logPlusNorm z ≤ Real.log (max (1 : ℝ) N) + B := by
  have hexp1 : (1 : ℝ) ≤ Real.exp B := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hB
  have hNmax : (0 : ℝ) ≤ max 1 N := le_trans zero_le_one (le_max_left _ _)
  have hmax : max (1 : ℝ) ‖z‖ ≤ max 1 N * Real.exp B := by
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 N * Real.exp B :=
          mul_le_mul (le_max_left _ _) hexp1 zero_le_one hNmax
    · exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  have hpos : (0 : ℝ) < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hden : (0 : ℝ) < max 1 N * Real.exp B :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.exp_pos _)
  rw [logPlusNorm]
  calc Real.log (max 1 ‖z‖) ≤ Real.log (max 1 N * Real.exp B) := Real.log_le_log hpos hmax
    _ = Real.log (max 1 N) + B := by
      rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        (Real.exp_ne_zero _), Real.log_exp]

private theorem norm_list_sum_le_count (L : List ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ z ∈ L, logPlusNorm z ≤ B) :
    ‖L.sum‖ ≤ (L.length : ℝ) * Real.exp B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : ‖a‖ ≤ Real.exp B :=
      (norm_le_exp_logPlus a).trans (Real.exp_le_exp.mpr (hL a List.mem_cons_self))
    have ih' := ih (fun z hz => hL z (List.mem_cons_of_mem a hz))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    calc ‖a + L.sum‖ ≤ ‖a‖ + ‖L.sum‖ := norm_add_le _ _
      _ ≤ Real.exp B + (L.length : ℝ) * Real.exp B := add_le_add ha ih'
      _ = ((L.length : ℝ) + 1) * Real.exp B := by ring

private theorem norm_multiset_listSum_le {ι : Type} (m : Multiset ι) (term : ι → List ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hterm : ∀ i ∈ m, ∀ z ∈ term i, logPlusNorm z ≤ B) :
    ‖(m.map (fun i => (term i).sum)).sum‖ ≤
      (m.map (fun i => ((term i).length : ℝ))).sum * Real.exp B := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := norm_list_sum_le_count (term a) hB
      (fun z hz => hterm a (Multiset.mem_cons_self _ _) z hz)
    have ih' := ih (fun i hi => hterm i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    calc ‖(term a).sum + (s.map (fun i => (term i).sum)).sum‖ ≤
          ‖(term a).sum‖ + ‖(s.map (fun i => (term i).sum)).sum‖ := norm_add_le _ _
      _ ≤ ((term a).length : ℝ) * Real.exp B +
          (s.map (fun i => ((term i).length : ℝ))).sum * Real.exp B := add_le_add ha ih'
      _ = (((term a).length : ℝ) + (s.map (fun i => ((term i).length : ℝ))).sum) *
          Real.exp B := by ring

private theorem sum_lengths_const {ι : Type} (m : Multiset ι) (L : ι → List ℂ) (c : ℕ)
    (hL : ∀ i ∈ m, (L i).length = c) :
    (m.map (fun i => ((L i).length : ℝ))).sum = (Multiset.card m : ℝ) * (c : ℝ) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : (L a).length = c := hL a (Multiset.mem_cons_self _ _)
    have hs : ∀ i ∈ s, (L i).length = c := fun i hi => hL i (Multiset.mem_cons_of_mem hi)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih hs, ha]
    ring

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2

private theorem log_count_le (c len : ℕ) :
    Real.log (max (1 : ℝ) ((c * 2 ^ len : ℕ) : ℝ)) ≤ (c : ℝ) + (len : ℝ) := by
  by_cases hc : c = 0
  · simp only [hc, zero_mul, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one, zero_add]
    exact Nat.cast_nonneg _
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have hNpos : (0 : ℕ) < c * 2 ^ len := Nat.mul_pos hcpos (pow_pos (by decide : 0 < 2) _)
    have hN : (1 : ℝ) ≤ ((c * 2 ^ len : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hNpos
    have hcast : ((c * 2 ^ len : ℕ) : ℝ) = (c : ℝ) * (2 : ℝ) ^ len := by
      rw [Nat.cast_mul, Nat.cast_pow]
      rfl
    have hlog : Real.log ((c * 2 ^ len : ℕ) : ℝ) =
        Real.log (c : ℝ) + (len : ℝ) * Real.log 2 := by
      rw [hcast, Real.log_mul (Nat.cast_ne_zero.mpr hc)
        (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
    rw [max_eq_right hN, hlog]
    have hlogc : Real.log (c : ℝ) ≤ (c : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hcpos)
      linarith
    have hlen : (len : ℝ) * Real.log 2 ≤ (len : ℝ) := by
      have := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg len)
      simpa using this
    linarith

private theorem log_pow_two_le_length (len : ℕ) :
    Real.log (max (1 : ℝ) ((2 ^ len : ℕ) : ℝ)) ≤ (len : ℝ) := by
  have hpow : (1 : ℕ) ≤ 2 ^ len := Nat.one_le_pow len 2 (by decide)
  have hN : (1 : ℝ) ≤ ((2 ^ len : ℕ) : ℝ) := by exact_mod_cast hpow
  rw [max_eq_right hN, Nat.cast_pow]
  calc Real.log ((2 : ℝ) ^ len) = (len : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (len : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)
    _ = (len : ℝ) := by ring

private theorem length_add_one_le_extra (V₁ V₂ : PacketAtlas Tag F n b)
    (L : PacketRequest m n k b) {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ L.derivatives) :
    (word.length : ℝ) + 1 ≤ prodGrowthExtra V₁ V₂ L := by
  have hlen : word.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
  have hlen' : (word.length : ℝ) ≤ ((L.derivatives.sup List.length : ℕ) : ℝ) := by
    exact_mod_cast hlen
  have hsum : 0 ≤ (tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold prodGrowthExtra
  linarith

private theorem card_add_length_le_extra (V₁ V₂ : PacketAtlas Tag F n b)
    (L : PacketRequest m n k b) {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hμ : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels L)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ L.derivatives) :
    ((prodFiber V₁ V₂ sign d μ).card : ℝ) + (word.length : ℝ) ≤
      prodGrowthExtra V₁ V₂ L := by
  have hproj := Finset.single_le_sum
    (f := fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hμ
  have hcard : ((prodFiber V₁ V₂ sign d μ).card : ℝ) ≤
      (tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ) := hproj
  have hlen : word.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
  have hlen' : (word.length : ℝ) ≤ ((L.derivatives.sup List.length : ℕ) : ℝ) := by
    exact_mod_cast hlen
  unfold prodGrowthExtra
  calc ((prodFiber V₁ V₂ sign d μ).card : ℝ) + (word.length : ℝ)
      ≤ ((tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ)) +
          ((L.derivatives.sup List.length : ℕ) : ℝ) := add_le_add hcard hlen'
    _ ≤ ((tailGrowthLabels L).sum fun x => ((prodFiber V₁ V₂ x.1 x.2.1 x.2.2).card : ℝ)) +
          ((L.derivatives.sup List.length : ℕ) : ℝ) + 1 :=
        le_add_of_nonneg_right zero_le_one

private theorem absorb_scale {A1 A2 extra X : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hextra : 0 ≤ extra) (hX : 1 ≤ X) {B : ℝ}
    (hB : B ≤ A1 * X + A2 * X + extra) :
    B ≤ (A1 + A2 + extra) * X := by
  have hextraX : extra ≤ extra * X := by
    calc extra = extra * 1 := by ring
      _ ≤ extra * X := mul_le_mul_of_nonneg_left hX hextra
  linarith

private theorem derivativePartitions_sublist {α : Type} (word : List α)
    {p : List α × List α} (hp : p ∈ derivativePartitions word) :
    p.1.Sublist word ∧ p.2.Sublist word := by
  induction word generalizing p with
  | nil =>
    have hp' : p = ([], []) := by simpa [derivativePartitions] using hp
    subst p
    exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | cons a word ih =>
    simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨(ih hq).1.cons_cons a, (ih hq).2.cons a⟩
    · exact ⟨(ih hq).1.cons a, (ih hq).2.cons_cons a⟩

open Classical in
private theorem factorLabel_mem (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    (L : PacketRequest m n k b) (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hμ : (sign, ⟨d, μ⟩) ∈ L.labels) (q : Space d.val × Space d.val)
    (hq : q ∈ prodFiber V₁ V₂ sign d μ) :
    (sign, (⟨d, if left then q.1 else q.2⟩ : PacketLabel m)) ∈
      (factorRequest V₁ V₂ left L).labels := by
  refine Finset.mem_biUnion.mpr ⟨(sign, ⟨d, μ⟩), hμ, ?_⟩
  exact Finset.mem_image.mpr ⟨q, hq, rfl⟩

private theorem root_jet_log_le
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ s ∈ derivativePartitions word,
      logPlusNorm ((L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1)
    (h2 : ∀ s ∈ derivativePartitions word,
      logPlusNorm ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word z) ≤
      (word.length : ℝ) + B1 + B2 := by
  rw [root_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign word hz]
  let terms : List ℂ := (derivativePartitions word).map fun s =>
    (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z * (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z
  have hB : 0 ≤ B1 + B2 := add_nonneg hB1 hB2
  have hterms : ∀ w ∈ terms, logPlusNorm w ≤ B1 + B2 := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact (logPlusNorm_mul_le _ _).trans (add_le_add (h1 s hs) (h2 s hs))
  have hnorm := norm_list_sum_le_count terms hB hterms
  have hlog := logPlusNorm_of_norm_le hB (Nat.cast_nonneg _) hnorm
  have hcount : Real.log (max (1 : ℝ) (terms.length : ℝ)) ≤ (word.length : ℝ) := by
    have hlen : terms.length = 2 ^ word.length := by
      simp only [terms, List.length_map, length_derivativePartitions]
    rw [hlen]
    exact log_pow_two_le_length word.length
  refine (hlog.trans (add_le_add_left hcount (B1 + B2))).trans ?_
  apply le_of_eq
  ring

private theorem fiber_jet_log_le_all
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨d, μ⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (h1 : ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₁.raw sign ⟨d, q.val.1⟩).jet s.1 z) ≤ B1)
    (h2 : ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₂.raw sign ⟨d, q.val.2⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨d, μ⟩).jet word z) ≤
      ((prodFiber V₁ V₂ sign d μ).card : ℝ) + (word.length : ℝ) + B1 + B2 := by
  rw [fiber_jet_eq_all hN₁ hN₂ L₁ L₂ Lp hL sign d μ hne word hz]
  let ι := RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ
  let fiber := prodFiber V₁ V₂ sign d μ
  let term : ι → List ℂ := fun q =>
    (derivativePartitions word).map fun s =>
      (L₁.raw sign ⟨d, q.val.1⟩).jet s.1 z *
        (L₂.raw sign ⟨d, q.val.2⟩).jet s.2 z
  let m : Multiset ι := (Finset.univ : Finset ι).val
  have hB : 0 ≤ B1 + B2 := add_nonneg hB1 hB2
  have hterm : ∀ i ∈ m, ∀ w ∈ term i, logPlusNorm w ≤ B1 + B2 := by
    intro i _ w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact (logPlusNorm_mul_le _ _).trans (add_le_add (h1 i s hs) (h2 i s hs))
  have hlen : ∀ i ∈ m, (term i).length = 2 ^ word.length := by
    intro i _
    simp only [term, List.length_map, length_derivativePartitions]
  have hnorm0 := norm_multiset_listSum_le m term hB hterm
  have hsumlen := sum_lengths_const m term (2 ^ word.length) hlen
  have hcard : Multiset.card m = fiber.card := by
    unfold m
    rw [Finset.card_val, Finset.card_univ]
    exact Fintype.card_coe fiber
  have hjeteq : (∑ q : ι, (term q).sum) = (m.map (fun i => (term i).sum)).sum := by
    unfold m
    rfl
  rw [hjeteq]
  have hnorm : ‖(m.map (fun i => (term i).sum)).sum‖ ≤
      ((fiber.card * 2 ^ word.length : ℕ) : ℝ) * Real.exp (B1 + B2) := by
    rw [hsumlen, hcard] at hnorm0
    have hmul : (fiber.card : ℝ) * ((2 ^ word.length : ℕ) : ℝ) =
        ((fiber.card * 2 ^ word.length : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
    rw [hmul] at hnorm0
    exact hnorm0
  have hlog := logPlusNorm_of_norm_le hB (Nat.cast_nonneg _) hnorm
  refine (hlog.trans (add_le_add_left (log_count_le fiber.card word.length) (B1 + B2))).trans ?_
  apply le_of_eq
  simp only [fiber]
  ring

private theorem product_jet_log_le_all
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (Lreq : PacketRequest m n k b)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hα : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels Lreq)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ Lreq.derivatives)
    {z : ℂ} (hz : z ∈ Lp.domain sign ⟨d, μ⟩)
    {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hroot1 : (⟨d, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩ →
      ∀ s ∈ derivativePartitions word,
        logPlusNorm ((L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z) ≤ B1 ∧
        logPlusNorm ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z) ≤ B2)
    (hfiber1 : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
      ∀ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
        ∀ s ∈ derivativePartitions word,
          logPlusNorm ((L₁.raw sign ⟨d, q.val.1⟩).jet s.1 z) ≤ B1 ∧
          logPlusNorm ((L₂.raw sign ⟨d, q.val.2⟩).jet s.2 z) ≤ B2) :
    logPlusNorm ((Lp.raw sign ⟨d, μ⟩).jet word z) ≤
      prodGrowthExtra V₁ V₂ Lreq + B1 + B2 := by
  by_cases hroot : (⟨d, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp hroot
    have hj : p.castSucc = d := hfst.symm
    subst hj
    have hαeq : μ = π + π' := eq_of_heq hsnd
    subst hαeq
    have hb := hroot1 rfl
    have hlog := root_jet_log_le hN₁ hN₂ L₁ L₂ Lp hL sign word hz hB1 hB2
      (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2)
    have hlen := length_add_one_le_extra V₁ V₂ Lreq hw
    linarith
  · have hb := hfiber1 hroot
    have hlog := fiber_jet_log_le_all hN₁ hN₂ L₁ L₂ Lp hL sign d μ hroot word hz hB1 hB2
      (fun q s hs => (hb q s hs).1) (fun q s hs => (hb q s hs).2)
    have hcard := card_add_length_le_extra V₁ V₂ Lreq hα hw
    linarith

private theorem finRange_map_mul_sum {n : ℕ} (v : Fin n → ℂ) (c : ℂ) :
    ((List.finRange n).map fun q => v q * c).sum = (∑ q : Fin n, v q) * c := by
  rw [← List.ofFn_eq_map, ofFn_value_sum]

private theorem finRange_map_sum {n : ℕ} (v : Fin n → ℂ) :
    ((List.finRange n).map v).sum = ∑ q : Fin n, v q := by
  have := finRange_map_mul_sum v 1
  simp only [mul_one] at this
  exact this

private theorem list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℂ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  have hmap : L.map f = (List.finRange L.length).map (fun i => f L[i]) := by
    refine List.ext_get (by simp) ?_
    intro n h1 h2
    simp
  rw [hmap, finRange_map_sum]

private theorem wordSplits_eq_derivativePartitions {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    wordSplits word = derivativePartitions word := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    simp only [wordSplits, derivativePartitions, ih]

private theorem card_fin_sum_fin (a b : ℕ) : Fintype.card (Fin a ⊕ Fin b) = a + b := by
  simp [Fintype.card_sum, Fintype.card_fin]

private theorem sum_fintype_bound {α : Type*} [Fintype α] (f : α → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) :
    (∑ i : α, f i) ≤ Fintype.card α * c := by
  calc (∑ i : α, f i) ≤ ∑ i : α, c := Finset.sum_le_sum (fun i _ => h i)
    _ = Fintype.card α * c := by simp

private theorem sum_fin_mul {n : ℕ} (v : Fin n → ℂ) (c : ℂ) :
    (∑ q : Fin n, v q * c) = (∑ q : Fin n, v q) * c := by
  rw [← Finset.sum_mul]

/-- The lifted defect at the product root is the Leibniz expansion of factor defects and jets. -/
private theorem root_liftedDefect
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).domain)
    (hdom : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩) :
    liftedDefect (Lp.raw sign ⟨p.castSucc, π + π'⟩) word direction z =
      ((derivativePartitions word).map fun s =>
        liftedDefect (L₁.raw sign ⟨p.castSucc, π⟩) s.1 direction z *
          (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 z +
        (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 z *
          liftedDefect (L₂.raw sign ⟨p.castSucc, π'⟩) s.2 direction z).sum := by
  cases direction with
  | independent m₀ =>
    dsimp [liftedDefect]
    have hz_dom : z ∈ Lp.domain sign ⟨p.castSucc, π + π'⟩ := hdom
    rw [root_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign ((m₀, true) :: word) hz_dom,
        root_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign ((m₀, false) :: word) hz_dom]
    simp_rw [← wordSplits_eq_derivativePartitions]
    exact wordSplits_independent_defect
      (fun s => (L₁.raw sign ⟨p.castSucc, π⟩).jet s z)
      (fun s => (L₂.raw sign ⟨p.castSucc, π'⟩).jet s z)
      word m₀
  | path =>
    have hlocal : (Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word =ᶠ[𝓝 z]
        fun w => ((derivativePartitions word).map fun s =>
          (L₁.raw sign ⟨p.castSucc, π⟩).jet s.1 w * (L₂.raw sign ⟨p.castSucc, π'⟩).jet s.2 w).sum := by
      filter_upwards [(Lp.domain_open sign ⟨p.castSucc, π + π'⟩).mem_nhds hdom] with w hw
      exact root_jet_eq hN₁ hN₂ L₁ L₂ Lp hL sign word hw
    have hd1 (s : List (ComplexDerivativeSlot (n + k))) :
        DifferentiableAt ℝ ((L₁.raw sign ⟨p.castSucc, π⟩).jet s) z :=
      liftedEvaluation_jet_differentiableAt T sign p (L₁.raw sign ⟨p.castSucc, π⟩)
        (L₁.domain_open sign ⟨p.castSucc, π⟩) hz (hL.1 sign z hdom).1 s
    have hd2 (s : List (ComplexDerivativeSlot (n + k))) :
        DifferentiableAt ℝ ((L₂.raw sign ⟨p.castSucc, π'⟩).jet s) z :=
      liftedEvaluation_jet_differentiableAt T sign p (L₂.raw sign ⟨p.castSucc, π'⟩)
        (L₂.domain_open sign ⟨p.castSucc, π'⟩) hz (hL.1 sign z hdom).2 s
    change pathDefectAt ((Lp.raw sign ⟨p.castSucc, π + π'⟩).jet word) z = _
    rw [pathDefectAt_congr hlocal]
    exact pathDefectAt_list_mul (derivativePartitions word) _ _
      (fun s _ => hd1 s.1) (fun s _ => hd2 s.2)

/-- The lifted defect off the product root is the fiber sum of Leibniz expansions. -/
private theorem fiber_liftedDefect
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val)
    (hne : (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    (band : Fin m)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain)
    (hdom : z ∈ Lp.domain sign ⟨d, μ⟩) :
    liftedDefect (Lp.raw sign ⟨d, μ⟩) word direction z =
      ∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ,
        ((derivativePartitions word).map fun s =>
          liftedDefect (L₁.raw sign ⟨d, q.val.1⟩) s.1 direction z *
            (L₂.raw sign ⟨d, q.val.2⟩).jet s.2 z +
          (L₁.raw sign ⟨d, q.val.1⟩).jet s.1 z *
            liftedDefect (L₂.raw sign ⟨d, q.val.2⟩) s.2 direction z).sum := by
  let ι := RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign d μ
  cases direction with
  | independent m₀ =>
    dsimp [liftedDefect]
    have hz_dom : z ∈ Lp.domain sign ⟨d, μ⟩ := hdom
    rw [fiber_jet_eq_all hN₁ hN₂ L₁ L₂ Lp hL sign d μ hne ((m₀, true) :: word) hz_dom,
        fiber_jet_eq_all hN₁ hN₂ L₁ L₂ Lp hL sign d μ hne ((m₀, false) :: word) hz_dom]
    simp_rw [← wordSplits_eq_derivativePartitions]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro q _
    exact wordSplits_independent_defect
      (fun s => (L₁.raw sign ⟨d, q.val.1⟩).jet s z)
      (fun s => (L₂.raw sign ⟨d, q.val.2⟩).jet s z)
      word m₀
  | path =>
    have hlocal : (Lp.raw sign ⟨d, μ⟩).jet word =ᶠ[𝓝 z]
        fun w => ∑ q : ι, ((derivativePartitions word).map fun s =>
          (L₁.raw sign ⟨d, q.val.1⟩).jet s.1 w * (L₂.raw sign ⟨d, q.val.2⟩).jet s.2 w).sum := by
      filter_upwards [(Lp.domain_open sign ⟨d, μ⟩).mem_nhds hdom] with w hw
      exact fiber_jet_eq_all hN₁ hN₂ L₁ L₂ Lp hL sign d μ hne word hw
    have hd1 (q : ι) (s : List (ComplexDerivativeSlot (n + k))) :
        DifferentiableAt ℝ ((L₁.raw sign ⟨d, q.val.1⟩).jet s) z :=
      liftedEvaluation_jet_differentiableAt T sign band (L₁.raw sign ⟨d, q.val.1⟩)
        (L₁.domain_open sign ⟨d, q.val.1⟩) hz (hL.2.1 sign d μ hne z hdom q.val q.2).1 s
    have hd2 (q : ι) (s : List (ComplexDerivativeSlot (n + k))) :
        DifferentiableAt ℝ ((L₂.raw sign ⟨d, q.val.2⟩).jet s) z :=
      liftedEvaluation_jet_differentiableAt T sign band (L₂.raw sign ⟨d, q.val.2⟩)
        (L₂.domain_open sign ⟨d, q.val.2⟩) hz (hL.2.1 sign d μ hne z hdom q.val q.2).2 s
    have hdiff_term (q : ι) :
        DifferentiableAt ℝ (fun w => ((derivativePartitions word).map fun s =>
          (L₁.raw sign ⟨d, q.val.1⟩).jet s.1 w * (L₂.raw sign ⟨d, q.val.2⟩).jet s.2 w).sum) z :=
      differentiableAt_list_sum (derivativePartitions word) _ (fun s _ => (hd1 q s.1).mul (hd2 q s.2))
    change pathDefectAt ((Lp.raw sign ⟨d, μ⟩).jet word) z = _
    rw [pathDefectAt_congr hlocal]
    rw [pathDefectAt_finset (Finset.univ : Finset ι) _ (fun q _ => hdiff_term q)]
    refine Finset.sum_congr rfl ?_
    intro q _
    exact pathDefectAt_list_mul (derivativePartitions word) _ _
      (fun s _ => hd1 q s.1) (fun s _ => hd2 q s.2)

/-- The Leibniz formula over the full fiber includes the root, whose
only pair is the pair of normal prefixes. Differentiation uses a neighborhood
in the actual open raw domain.
Source: 04-calculus.tex:245–268,356–402,407–429. -/
private theorem product_liftedDefect
    {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {Ev : PacketEvaluation C T}
    {S₁ S₂ S : PacketRequest m n k b}
    (L₁ : TailEvalOn S₁ V₁ Ev) (L₂ : TailEvalOn S₂ V₂ Ev)
    (Lp : TailEvalOn S (productAtlas hN₁ hN₂) Ev)
    (hL : ProductEvalSpec hN₁ hN₂ L₁ L₂ Lp)
    (sign : Bool) (j : Fin m) (μ : Space j.val)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hdom : z ∈ Lp.domain sign ⟨j.castSucc, μ⟩) :
    liftedDefect (Lp.raw sign ⟨j.castSucc, μ⟩) word direction z =
      ∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign j.castSucc μ,
        ((derivativePartitions word).map fun s =>
          liftedDefect (L₁.raw sign ⟨j.castSucc, q.val.1⟩) s.1 direction z *
            (L₂.raw sign ⟨j.castSucc, q.val.2⟩).jet s.2 z +
          (L₁.raw sign ⟨j.castSucc, q.val.1⟩).jet s.1 z *
            liftedDefect (L₂.raw sign ⟨j.castSucc, q.val.2⟩) s.2 direction z).sum := by
  classical
  by_cases hr : (⟨j.castSucc, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · have hj : j = p := Fin.castSucc_injective _ (congrArg Sigma.fst hr)
    subst j
    have hm : μ = π + π' := eq_of_heq (Sigma.ext_iff.mp hr).2
    subst μ
    let x : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign p.castSucc (π + π') :=
      ⟨(π, π'), rootPair_mem_prodFiber hN₁ hN₂ sign⟩
    rw [Finset.sum_eq_single x]
    · exact root_liftedDefect hN₁ hN₂ L₁ L₂ Lp hL sign word direction hz hdom
    · intro q _ hn
      exact False.elim (hn (Subtype.ext (product_root_pair_unique hN₁ hN₂ q.property)))
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  · exact fiber_liftedDefect hN₁ hN₂ L₁ L₂ Lp hL sign j.castSucc μ hr word direction j hz hdom

private theorem sum_scale_re_nonneg {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 ≤ ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact (hpos.trans_le (G.retained_buffer sign j i z hji hz)).le


section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

set_option maxHeartbeats 3200000 in
/-- Each contribution to the product rule uses the original term's local
cutoff and the competing jet on their common admitted region. A pair
of selected origin certificates gives the corresponding certificate of
the product. The common precision factor one half precedes the family.
Source: 03-separation.tex:174–205 and 04-calculus.tex:245–313,407–429. -/
theorem productLabelBounds_with_source_controls_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E a))
    (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a))
    (hL : ∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (hDomains : ∀ a, ProductEvalDomains hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (TB₁ : TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂)
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn) :
    ∃ LB : TailLabelBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B Lp,
      ∀ theta : ℝ,
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta →
        Hilbert16.IndependentDerivatives.TailSourceFactorOutput B LB (theta / 2) := by
  classical
  let S_req := tailRequested p (π + π') R
  let S₁ := tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)
  let S₂ := tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)
  obtain ⟨r₁, hr₁, hr₁', join₁⟩ := exists_selected_join_reserve TB₁.toTailLabelBoundsOn
  obtain ⟨r₂, hr₂, hr₂', join₂⟩ := exists_selected_join_reserve TB₂.toTailLabelBoundsOn
  let maxJR := max r₁ r₂
  have hmaxJR0 : 0 < maxJR := B.joinReserve_positive.trans_le (hr₁.trans (le_max_left _ _))
  have hmaxJR1 : maxJR < 1 := max_lt hr₁' hr₂'
  let lambda := (maxJR + 1) / 2
  have hlambda : 0 < lambda := by dsimp [lambda]; linarith
  have hlambda1 : lambda < 1 := by dsimp [lambda]; linarith
  have hhalf : (1 / 2 : ℝ) ≤ lambda := by dsimp [lambda]; linarith
  have hmaxJR_lt_lambda : maxJR < lambda := by dsimp [lambda]; linarith
  let jr := maxJR / lambda
  have hjr1 : jr < 1 := (div_lt_one hlambda).mpr hmaxJR_lt_lambda
  have hjr_lambda : jr * lambda = maxJR := div_mul_cancel₀ maxJR hlambda.ne'
  have hjr : B.joinReserve ≤ jr := by
    refine hr₁.trans ((le_max_left r₁ r₂).trans ((le_div_iff₀ hlambda).mpr ?_))
    exact mul_le_of_le_one_right hmaxJR0.le hlambda1.le
  let targetPrec := min TB₁.sourcePrecision TB₂.sourcePrecision
  have htargetPrec : 0 < targetPrec := lt_min TB₁.sourcePrecision_positive TB₂.sourcePrecision_positive
  let prec := lambda * targetPrec
  have hprec0 : 0 < prec := mul_pos hlambda htargetPrec
  obtain ⟨K₁, G₁, _, he₁, pay₁⟩ := paid.1 lambda hlambda hlambda1
  obtain ⟨K₂, G₂, _, he₂, pay₂⟩ := paid.2 lambda hlambda hlambda1
  let extra := prodGrowthExtra T₁.atlas T₂.atlas S_req
  have hextra0 : 0 ≤ extra := by
    unfold extra prodGrowthExtra
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have gx : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas true S_req)
      S₁ T₁.atlas A L₁ TB₁.constant := by
    refine ⟨TB₁.threshold, TB₁.threshold_expressions, ?_, ?_⟩
    · intro i sign j α w hw z hz
      exact TB₁.growth i sign j α w hw z
        ⟨hz.1, product_factor_request_at hN₁ hN₂ true hz.2⟩
    · intro i sign j α w hw z hz hd
      exact TB₁.side_growth i sign j α w hw z hz
        (product_factor_request_at hN₁ hN₂ true hd)
  have gy : TailLabelGrowth (factorRequest T₁.atlas T₂.atlas false S_req)
      S₂ T₂.atlas A L₂ TB₂.constant := by
    refine ⟨TB₂.threshold, TB₂.threshold_expressions, ?_, ?_⟩
    · intro i sign j α w hw z hz
      exact TB₂.growth i sign j α w hw z
        ⟨hz.1, product_factor_request_at hN₁ hN₂ false hz.2⟩
    · intro i sign j α w hw z hz hd
      exact TB₂.side_growth i sign j α w hw z hz
        (product_factor_request_at hN₁ hN₂ false hd)
  obtain ⟨G, hG, gband, gside⟩ :=
    productGrowth T₁ T₂ hN₁ hN₂ R S_req A E L₁ L₂ Lp hL _ _ gx gy
  let H : RateThreshold m := ⟨(TB₁.threshold.comparisons ++ TB₂.threshold.comparisons) ++
    ((G.comparisons ++ (productColumnThreshold A).comparisons) ++ (G₁.comparisons ++ G₂.comparisons))⟩
  have hthresh_exp : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact (List.mem_append.mp h).elim (TB₁.threshold_expressions e) (TB₂.threshold_expressions e)
    · rcases List.mem_append.mp h with h | h
      · exact (List.mem_append.mp h).elim (hG e) (productColumnThreshold_expressions A e)
      · exact (List.mem_append.mp h).elim (he₁ e) (he₂ e)
  have hthresh_base : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ (TB₁.threshold_base e he))
  have hready1 {P : FreePath F} {u} (h : H.Ready P u) : TB₁.threshold.Ready P u :=
    fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he))
  have hready2 {P : FreePath F} {u} (h : H.Ready P u) : TB₂.threshold.Ready P u :=
    fun e he => h e (List.mem_append_left _ (List.mem_append_right _ he))
  have hreadyG {P : FreePath F} {u} (h : H.Ready P u) : G.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hreadyC {P : FreePath F} {u} (h : H.Ready P u) : (productColumnThreshold A).Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have ready₁ {P : FreePath F} {u} (h : H.Ready P u) : G₁.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have ready₂ {P : FreePath F} {u} (h : H.Ready P u) : G₂.Ready P u :=
    fun e he => h e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  let P := max (TB₁.constant * Real.exp K₁) (TB₂.constant * Real.exp K₂)
  let cnst := max (|TB₁.constant| + |TB₂.constant| + extra) P
  have hcnst0 : 0 < cnst := lt_of_lt_of_le
    (mul_pos TB₁.constant_positive (Real.exp_pos K₁)) ((le_max_left _ _).trans (le_max_right _ _))
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (Lp i).room
  have hdom : ∀ i sign α (z : ℂ), ((A.test i).onTail S_req (Lp i).room).InWindow H z.re →
      (A.test i).MainDemandAt S_req sign α z → z ∈ (Lp i).domain sign α := by
    intro i sign α z time used
    by_cases eq : α = ⟨p.castSucc, π + π'⟩
    · subst α
      rw [(hDomains i).1 sign]
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign
      exact ⟨TB₁.coverage i sign _ z ⟨time.1, hready1 time.2⟩
        (product_factor_demand hN₁ hN₂ true hq used),
        TB₂.coverage i sign _ z ⟨time.1, hready2 time.2⟩
        (product_factor_demand hN₁ hN₂ false hq used)⟩
    · obtain ⟨d, μ⟩ := α
      rw [(hDomains i).2 sign d μ eq]
      refine Set.mem_iInter.mpr fun q => ?_
      exact ⟨TB₁.coverage i sign _ z ⟨time.1, hready1 time.2⟩
          (product_factor_demand hN₁ hN₂ true q.property used),
        TB₂.coverage i sign _ z ⟨time.1, hready2 time.2⟩
          (product_factor_demand hN₁ hN₂ false q.property used)⟩
  have hlosses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i sign (j : Fin m) z U, z ∈ ((A.test i).geometry.room sign j).domain →
      NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData eta c i sign j z U →
      (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((A.test i).geometry.room sign' j').domain →
        |(((A.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤ eta * U + c) →
      ∀ sign' α, (A.test i).MainLossDemandAt S_req sign' α z →
      ∀ word ∈ S_req.derivatives, z ∈ (Lp i).lossDomain sign' α →
        logPlusNorm (((Lp i).raw sign' α).jet word z) ≤
          (TB₁.lossFactor + TB₂.lossFactor) * (eta * U + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by
    intro eta c hEta hc i sign j z U hzdom hloss hScales sign' α ha word hw hzLpl
    have hzLp : z ∈ (Lp i).domain sign' α := by
      unfold TailEvalOn.lossDomain at hzLpl
      split_ifs at hzLpl
      · exact hzLpl.2
      · exact hzLpl
    have below (h : α.1.val < m) :
        z ∈ ((A.test i).geometry.room sign' ⟨α.1.val, h⟩).belowSide := by
      unfold TailEvalOn.lossDomain at hzLpl
      rw [dif_pos h] at hzLpl
      exact hzLpl.1
    have hs := hScales sign j j le_rfl hzdom
    have hV : 0 ≤ eta * U + c := by
      have := abs_nonneg (((A.test i).geometry.determination sign j).scale j z).re
      have := logPlusNorm_nonneg (((A.test i).geometry.determination sign j).scale j z)
      linarith [hs]
    let B1 := TB₁.lossFactor * (eta * U + c) + TB₁.lossOffset
    let B2 := TB₂.lossFactor * (eta * U + c) + TB₂.lossOffset
    have hB10 : 0 ≤ B1 := add_nonneg (mul_nonneg TB₁.lossFactor_nonnegative hV) TB₁.lossOffset_nonnegative
    have hB20 : 0 ≤ B2 := add_nonneg (mul_nonneg TB₂.lossFactor_nonnegative hV) TB₂.lossOffset_nonnegative
    have hprod := product_jet_log_le_all hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) S_req sign' α.1 α.2
      (mem_tailGrowthLabels ha.requestedMainLabel) word hw hzLp
      hB10 hB20 ?_ ?_
    · calc logPlusNorm (((Lp i).raw sign' α).jet word z)
        _ ≤ extra + B1 + B2 := hprod
        _ = (TB₁.lossFactor + TB₂.lossFactor) * (eta * U + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by dsimp [B1, B2]; ring
    · intro hroot s hs
      have ha' : (A.test i).MainLossDemandAt S_req sign' ⟨p.castSucc, π + π'⟩ z := by
        rw [← hroot]
        exact ha
      have hzL := (hL i).1 sign' z (by rw [← hroot]; exact hzLp)
      have hpz : z ∈ ((A.test i).geometry.room sign' p).belowSide := by
        have hzl : z ∈ (Lp i).lossDomain sign' ⟨p.castSucc, π + π'⟩ := by
          rw [← hroot]
          exact hzLpl
        unfold TailEvalOn.lossDomain at hzl
        rw [dif_pos (show p.castSucc.val < m from p.isLt)] at hzl
        exact hzl.1
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign'
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      exact ⟨TB₁.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ true hq ha') s.1 hs₁
        (TailEvalOn.mem_lossDomain (fun _ => hpz) hzL.1),
        TB₂.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ false hq ha') s.2 hs₂
        (TailEvalOn.mem_lossDomain (fun _ => hpz) hzL.2)⟩
    · intro hfiber q s hs
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hzL := (hL i).2.1 sign' α.1 α.2 hfiber z hzLp q.val q.2
      exact ⟨TB₁.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ true q.property ha) s.1 hs₁
        (TailEvalOn.mem_lossDomain below hzL.1),
        TB₂.losses eta c hEta hc i sign j z U
        hzdom hloss hScales sign' _
        (product_factor_loss_demand hN₁ hN₂ false q.property ha) s.2 hs₂
        (TailEvalOn.mem_lossDomain below hzL.2)⟩
  have hjoin_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ i (j : Fin m) z,
      JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c) →
      ∀ sign (l : Fin m) (α : Space l.val), j < l → (A.test i).MainDemandAt S_req sign ⟨l.castSucc, α⟩ z →
      ∀ word ∈ S_req.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
      z ∈ (Lp i).domain sign ⟨l.castSucc, α⟩ →
        logPlusNorm (((Lp i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
          (TB₁.lossFactor + TB₂.lossFactor) * (eta * (A.test i).path.joinCost j z.re + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by
    intro eta c hEta hc i j z hjloss sign l α hjl ha word hw hzdom hzLp
    have hs := hjloss.2.2.2 sign l l hjl le_rfl hzdom
    have hV : 0 ≤ eta * (A.test i).path.joinCost j z.re + c := by
      have := abs_nonneg (((A.test i).geometry.determination sign l).scale l z).re
      have := logPlusNorm_nonneg (((A.test i).geometry.determination sign l).scale l z)
      linarith [hs]
    let B1 := TB₁.lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + TB₁.lossOffset
    let B2 := TB₂.lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + TB₂.lossOffset
    have hB10 : 0 ≤ B1 := add_nonneg (mul_nonneg TB₁.lossFactor_nonnegative hV) TB₁.lossOffset_nonnegative
    have hB20 : 0 ≤ B2 := add_nonneg (mul_nonneg TB₂.lossFactor_nonnegative hV) TB₂.lossOffset_nonnegative
    have hprod := product_jet_log_le_all hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) S_req sign l.castSucc α
      (mem_tailGrowthLabels ha.requestedMainLabel) word hw hzLp
      hB10 hB20 ?_ ?_
    · calc logPlusNorm (((Lp i).raw sign ⟨l.castSucc, α⟩).jet word z)
        _ ≤ extra + B1 + B2 := hprod
        _ = (TB₁.lossFactor + TB₂.lossFactor) * (eta * (A.test i).path.joinCost j z.re + c) +
            (TB₁.lossOffset + TB₂.lossOffset + extra) := by dsimp [B1, B2]; ring
    · intro hroot s hs
      have hs1 : s.1 ∈ (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)).derivatives :=
        R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs2 : s.2 ∈ (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)).derivatives :=
        R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hl : l = p := Fin.castSucc_injective _ (congrArg Sigma.fst hroot)
      have hzL := (hL i).1 sign z (by rw [← hroot]; exact hzLp)
      have ha' : (A.test i).MainDemandAt S_req sign ⟨p.castSucc, π + π'⟩ z := by
        rw [← hroot]
        exact ha
      have hq := rootPair_mem_prodFiber hN₁ hN₂ sign
      have hpz : z ∈ ((A.test i).geometry.room sign p).domain := hl ▸ hzdom
      have hjp : j < p := hl ▸ hjl
      exact ⟨TB₁.join_losses eta c hEta hc i j z hjloss sign p π hjp
        (product_factor_demand hN₁ hN₂ true hq ha') s.1 hs1 hpz hzL.1,
        TB₂.join_losses eta c hEta hc i j z hjloss sign p π' hjp
        (product_factor_demand hN₁ hN₂ false hq ha') s.2 hs2 hpz hzL.2⟩
    · intro hfiber q s hs
      have hs₁ := R.derivatives_sublist word hw s.1 (derivativePartitions_sublist word hs).1
      have hs₂ := R.derivatives_sublist word hw s.2 (derivativePartitions_sublist word hs).2
      have hzL := (hL i).2.1 sign l.castSucc α hfiber z hzLp q.val q.2
      exact ⟨TB₁.join_losses eta c hEta hc i j z hjloss sign l q.val.1 hjl
        (product_factor_demand hN₁ hN₂ true q.property ha) s.1 hs₁ hzdom hzL.1,
        TB₂.join_losses eta c hEta hc i j z hjloss sign l q.val.2 hjl
        (product_factor_demand hN₁ hN₂ false q.property ha) s.2 hs₂ hzdom hzL.2⟩
  let track (θ : ℝ) :=
    TailSourceFactorOutput B TB₁.toTailLabelBoundsOn θ ∧
      TailSourceFactorOutput B TB₂.toTailLabelBoundsOn θ
  let maxParts : ℕ := S_req.derivatives.sup (fun w => (derivativePartitions w).length)
  let maxFiber : ℕ := (tailGrowthLabels S_req).sup
    (fun lab => (prodFiber T₁.atlas T₂.atlas lab.1 lab.2.1 lab.2.2).card)
  let sourceCount := maxFiber * (maxParts * (TB₁.sourceCount + TB₂.sourceCount))
  have contributions : ∀ i sign (j : Fin m) (α : Space j.val),
      S_req.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ S_req.derivatives, ∀ direction,
      ∃ count : ℕ, ∃ item : Fin count → ProductContribution B i sign j H prec P jr track,
        count ≤ sourceCount ∧ (j.val = 0 → count = 0) ∧
        ∀ z ∈ ((A.test i).onTail S_req (Lp i).room).mainRegion S_req H sign j α,
          liftedDefect ((Lp i).raw sign ⟨j.castSucc, α⟩) word direction z =
            ∑ q, (item q).source.value z := by
    intro i sign j α ha word hw direction
    let D := ((A.test i).onTail S_req (Lp i).room).mainRegion S_req H sign j α
    let ι_fib := RawProductIndex T₁.atlas.coefficientFamily T₂.atlas.coefficientFamily sign j.castSucc α
    let ha1 (fib : ι_fib) : S₁.RequestedMainLabel sign ⟨j.castSucc, fib.val.1⟩ :=
      product_factor_requested hN₁ hN₂ true fib.property ha
    let ha2 (fib : ι_fib) : S₂.RequestedMainLabel sign ⟨j.castSucc, fib.val.2⟩ :=
      product_factor_requested hN₁ hN₂ false fib.property ha
    let parts := derivativePartitions word
    let hs1 (slot : Fin parts.length) : parts[slot.val].1 ∈ S₁.derivatives :=
      R.derivatives_sublist word hw _ (derivativePartitions_sublist word (List.get_mem parts slot)).1
    let hs2 (slot : Fin parts.length) : parts[slot.val].2 ∈ S₂.derivatives :=
      R.derivatives_sublist word hw _ (derivativePartitions_sublist word (List.get_mem parts slot)).2
    have d1 (fib : ι_fib) :
        D ⊆ ((A.test i).onTail S₁ (L₁ i).room).mainRegion S₁ TB₁.threshold sign j fib.val.1 :=
      fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready1 hz.1.2.2⟩,
        product_factor_demand hN₁ hN₂ true fib.property hz.2⟩
    have d2 (fib : ι_fib) :
        D ⊆ ((A.test i).onTail S₂ (L₂ i).room).mainRegion S₂ TB₂.threshold sign j fib.val.2 :=
      fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready2 hz.1.2.2⟩,
        product_factor_demand hN₁ hN₂ false fib.property hz.2⟩
    have used (fib : ι_fib) (slot : Fin parts.length) (z) (hz : z ∈ D) :
        ProductJetAt A T₁.atlas T₂.atlas S_req i sign j fib.val.1 fib.val.2
          parts[slot.val].1 parts[slot.val].2 z :=
      ⟨α, word, PacketTest.mainDemandAt_mono (orig i) hz.2, hw, fib.property, List.get_mem parts slot⟩
    let src1 (fib : ι_fib) (slot : Fin parts.length) :=
      TB₁.sources i sign j fib.val.1 (ha1 fib) parts[slot.val].1 (hs1 slot) direction
    let src2 (fib : ι_fib) (slot : Fin parts.length) :=
      TB₂.sources i sign j fib.val.2 (ha2 fib) parts[slot.val].2 (hs2 slot) direction
    let f1 (fib : ι_fib) (slot : Fin parts.length) :=
      ((L₁ i).raw sign ⟨j.castSucc, fib.val.1⟩).jet parts[slot.val].1
    let f2 (fib : ι_fib) (slot : Fin parts.length) :=
      ((L₂ i).raw sign ⟨j.castSucc, fib.val.2⟩).jet parts[slot.val].2
    have left (fib : ι_fib) (slot : Fin parts.length) (q : Fin (src1 fib slot).count) :
        ∃ item : ProductContribution B i sign j H prec P jr track,
          ∀ z ∈ D, item.source.value z = f2 fib slot z * ((src1 fib slot).source q).value z := by
      exact exists_product_contribution TB₁.toTailLabelBoundsOn
        (ha := ha1 fib) (hw := hs1 slot) (dir := direction) q D (d1 fib) (f2 fib slot)
        hhalf hlambda1.le (mul_le_mul_of_nonneg_left (min_le_left _ _) hlambda.le)
        (le_max_left _ _)
        (pay₁ i sign j fib.val.1 (ha1 fib) _ (hs1 slot) direction q fib.val.2 _
          (hs2 slot) D (d1 fib) (d2 fib) (fun _ hz => ready₁ hz.1.2.2) (used fib slot))
        (fun _ => hready1) (fun _ h => h.1)
        ((le_max_left r₁ r₂).trans_eq hjr_lambda.symm) join₁
    have right (fib : ι_fib) (slot : Fin parts.length) (q : Fin (src2 fib slot).count) :
        ∃ item : ProductContribution B i sign j H prec P jr track,
          ∀ z ∈ D, item.source.value z = f1 fib slot z * ((src2 fib slot).source q).value z := by
      exact exists_product_contribution TB₂.toTailLabelBoundsOn
        (ha := ha2 fib) (hw := hs2 slot) (dir := direction) q D (d2 fib) (f1 fib slot)
        hhalf hlambda1.le (mul_le_mul_of_nonneg_left (min_le_right _ _) hlambda.le)
        (le_max_right _ _)
        (pay₂ i sign j fib.val.2 (ha2 fib) _ (hs2 slot) direction q fib.val.1 _
          (hs1 slot) D (d2 fib) (d1 fib) (fun _ hz => ready₂ hz.1.2.2) (used fib slot))
        (fun _ => hready2) (fun _ h => h.2)
        ((le_max_right r₁ r₂).trans_eq hjr_lambda.symm) join₂
    choose leftItem leftEq using left
    choose rightItem rightEq using right
    let FiberIdx := Σ fib : ι_fib, Σ slot : Fin parts.length,
      (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)
    let fiberItem (idx : FiberIdx) : ProductContribution B i sign j H prec P jr track :=
      Sum.elim (leftItem idx.1 idx.2.1) (rightItem idx.1 idx.2.1) idx.2.2
    let e : Fin (Fintype.card FiberIdx) ≃ FiberIdx := (Fintype.equivFin FiberIdx).symm
    have hrc : j.val = 0 → Fintype.card FiberIdx = 0 := by
      intro hj0
      rw [Fintype.card_sigma]
      refine Finset.sum_eq_zero fun fib _ => ?_
      rw [Fintype.card_sigma]
      refine Finset.sum_eq_zero fun slot _ => ?_
      rw [card_fin_sum_fin]
      have h1 := (src1 fib slot).root_count hj0
      have h2 := (src2 fib slot).root_count hj0
      omega
    have hbound : (Fintype.card FiberIdx) ≤ (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card *
        ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by
      rw [Fintype.card_sigma]
      have hinner (fib : ι_fib) : Fintype.card (Σ slot : Fin (derivativePartitions word).length, (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)) ≤
          (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) := by
        rw [Fintype.card_sigma]
        calc (∑ slot : Fin (derivativePartitions word).length, Fintype.card (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count))
            = ∑ slot : Fin (derivativePartitions word).length, ((src1 fib slot).count + (src2 fib slot).count) := by simp
          _ ≤ ∑ slot : Fin (derivativePartitions word).length, (TB₁.sourceCount + TB₂.sourceCount) :=
            Finset.sum_le_sum fun slot _ => add_le_add (TB₁.source_count ..) (TB₂.source_count ..)
          _ = (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) := by simp
      calc (∑ fib : ι_fib, Fintype.card (Σ slot : Fin (derivativePartitions word).length, (Fin (src1 fib slot).count ⊕ Fin (src2 fib slot).count)))
          ≤ ∑ fib : ι_fib, (derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount) :=
            Finset.sum_le_sum fun fib _ => hinner fib
        _ = (Fintype.card ι_fib) * ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by simp
        _ = (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card * ((derivativePartitions word).length * (TB₁.sourceCount + TB₂.sourceCount)) := by
          rw [Fintype.card_coe]
    have hlen : parts.length ≤ maxParts :=
      Finset.le_sup (f := fun w => (derivativePartitions w).length) hw
    have hfib : (prodFiber T₁.atlas T₂.atlas sign j.castSucc α).card ≤ maxFiber :=
      Finset.le_sup (f := fun lab => (prodFiber T₁.atlas T₂.atlas lab.1 lab.2.1 lab.2.2).card)
        (mem_tailGrowthLabels ha)
    refine ⟨_, fun k => fiberItem (e k), hbound.trans
      (Nat.mul_le_mul hfib (Nat.mul_le_mul_right _ hlen)), hrc, ?_⟩
    intro z hz
    rw [product_liftedDefect hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) sign j α word direction
      (orig i sign j .band hz.1.1).1
      (hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2))]
    refine Eq.trans ?_ (Fintype.sum_equiv e _ (fun x => (fiberItem x).source.value z)
      (fun _ => rfl)).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun fib _ => ?_
    rw [list_map_sum_eq_fin_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun slot _ => ?_
    rw [Fintype.sum_sum_type]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · change _ = ∑ q, (leftItem fib slot q).source.value z
      refine (congrArg (fun a : ℂ => a * f2 fib slot z)
        ((src1 fib slot).exact_sum z (d1 fib hz))).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ =>
        (mul_comm _ _).trans (leftEq fib slot q z hz).symm
    · change _ = ∑ q, (rightItem fib slot q).source.value z
      refine (congrArg (fun a : ℂ => f1 fib slot z * a)
        ((src2 fib slot).exact_sum z (d2 fib hz))).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => (rightEq fib slot q z hz).symm
  choose count item spec using contributions
  let sources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (ha : S_req.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ S_req.derivatives)
      (direction : DefectDirection (n+k)) : TailSourcesOn (Lp i) sign j α word direction H :=
    { count := count i sign j α ha word hw direction
      cutoff := fun q => (item i sign j α ha word hw direction q).cutoff
      source := fun q => (item i sign j α ha word hw direction q).source
      domain := fun z hz => hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2)
      exact_sum := (spec i sign j α ha word hw direction).2.2
      root_count := (spec i sign j α ha word hw direction).2.1 }
  let LB : TailLabelBoundsOn S_req (productAtlas hN₁ hN₂) A E B Lp :=
    { constant := cnst
      constant_positive := hcnst0
      threshold := H
      threshold_expressions := hthresh_exp
      threshold_base := hthresh_base
      cap_control := TB₁.cap_control
      coverage := hdom
      growth := by
        intro i sign j α word hw z hz
        exact (gband i sign j α word hw z
          ⟨⟨hz.1.1, hz.1.2.1, hreadyG hz.1.2.2⟩, hz.2⟩).trans
            (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (sum_scale_re_nonneg (A.test i).geometry le_rfl (orig i sign j .band hz.1.1).1))
              (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (enteringExceptional_nonneg (A.test i).path j)))
      side_growth := by
        intro i sign j α word hw z hz used
        exact (gside i sign j α word hw z ⟨hz.1, hz.2.1, hreadyG hz.2.2⟩ used).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (sum_scale_re_nonneg (A.test i).geometry le_rfl (orig i sign j .fringe hz.1).1))
      safe_columns := fun i u col =>
        (productColumnBound hN₁ hN₂ (L₁ i) (L₂ i) (Lp i) (hL i) (H := H)
          (TB₁.safe_columns i u col) (TB₂.safe_columns i u col)
          (fun _ time => hready1 time) (fun _ time => hready2 time)
          (fun sign j z hz hr => productColumnThreshold_scale A i sign j z hz (hreadyC hr))
          (hdom i)).mono (fun _ time => time) (le_max_left _ _)
      sourceCount := sourceCount
      sourcePrecision := prec
      sourcePrecision_positive := hprec0
      sources := sources
      source_count := fun i sign j α ha w hw dir => (spec i sign j α ha w hw dir).1
      source_precision := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).precision
      source_prefactor := fun i sign j α ha w hw dir q =>
        (item i sign j α ha w hw dir q).prefactor.trans (le_max_right _ _)
      source_cost := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).costLower
      lossFactor := TB₁.lossFactor + TB₂.lossFactor
      lossFactor_nonnegative := add_nonneg TB₁.lossFactor_nonnegative TB₂.lossFactor_nonnegative
      lossOffset := TB₁.lossOffset + TB₂.lossOffset + extra
      lossOffset_nonnegative := add_nonneg
        (add_nonneg TB₁.lossOffset_nonnegative TB₂.lossOffset_nonnegative) hextra0
      losses := hlosses
      join_losses := hjoin_losses }
  refine ⟨LB, ?_⟩
  intro theta h₁ h₂
  refine ⟨div_nonneg h₁.factor_nonnegative (by norm_num), ?_, ⟨jr, hjr, hjr1, ?_⟩, ?_⟩
  · change (theta / 2) * B.sourcePrecision ≤ lambda * targetPrec
    calc
      _ = (1 / 2 : ℝ) * (theta * B.sourcePrecision) := by ring
      _ ≤ (1 / 2 : ℝ) * targetPrec :=
        mul_le_mul_of_nonneg_left (le_min h₁.common_precision h₂.common_precision) (by norm_num)
      _ ≤ lambda * targetPrec := mul_le_mul_of_nonneg_right hhalf htargetPrec.le
  · intro i sign j α ha w hw dir q node hm
    obtain ⟨a, hidx, hi, hs, hb, act, margin⟩ :=
      (item i sign j α ha w hw dir q).join theta ⟨h₁, h₂⟩ node hm
    exact ⟨a, hidx, hi, hs, hb, fun z hz => act z hz.2, margin⟩
  · intro i sign j α ha w hw dir q
    obtain ⟨a, hi, hs, hb, hm, hc, hp, hl, act⟩ :=
      (item i sign j α ha w hw dir q).retained theta ⟨h₁, h₂⟩
    exact ⟨a, hi, hs, hb, hm, hc, hp, hl, fun z hz => act z hz.2⟩

/-- Forgetting the retained source certificates leaves the label bounds
on exactly the same convolution. Source: 04-calculus.tex:245–313,407–429. -/
theorem productLabelBounds_exists (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas (E a))
    (Lp : ∀ a, TailEvalOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) (E a))
    (hL : ∀ a, ProductEvalSpec hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (hDomains : ∀ a, ProductEvalDomains hN₁ hN₂ (L₁ a) (L₂ a) (Lp a))
    (TB₁ : TailBoundsOn (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B L₂)
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn) :
    Nonempty (TailLabelBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B Lp) := by
  obtain ⟨LB, _⟩ := productLabelBounds_with_source_controls_exists T₁ T₂ hN₁ hN₂
    hπ hπ' R A E B L₁ L₂ Lp hL hDomains TB₁ TB₂ paid
  exact ⟨LB⟩

end

end Hilbert16.OwningSymbols
