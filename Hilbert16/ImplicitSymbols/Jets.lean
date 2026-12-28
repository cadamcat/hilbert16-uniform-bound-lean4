import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.PacketTests
/-!
# Higher-order jet–derivative conversions

A directional jet of any finite length is controlled by the corresponding
iterated Fréchet derivative, since every real basis direction is a unit
vector; conversely an iterated derivative is controlled by its directional
bounds together with an explicit dimension factor. The constants depend
only on the ambient dimensions and the requested order.
-/

noncomputable section

namespace Hilbert16.ImplicitSymbols

open Hilbert16.Blueprint
open Filter
open scoped Topology
open Filter
open scoped Topology

/-- The real basis direction of a derivative slot. -/
def jetDir {n : ℕ} (s : ComplexDerivativeSlot n) : ComplexSpace n :=
  Pi.single s.1 (if s.2 then Complex.I else (1 : ℂ))

/-- Every real basis direction is a unit vector. -/
theorem norm_jetDir {n : ℕ} (s : ComplexDerivativeSlot n) : ‖jetDir s‖ = 1 := by
  obtain ⟨j0, b⟩ := s
  show ‖(Pi.single j0 (if b then Complex.I else (1 : ℂ)) : ComplexSpace n)‖ = 1
  rw [Pi.norm_single]
  cases b <;> simp

/-- The basis directions of a derivative word, as a tuple. -/
def jetDirs {n : ℕ} : (w : List (ComplexDerivativeSlot n)) → (Fin w.length → ComplexSpace n)
  | [] => fun i => i.elim0
  | s :: rest => Matrix.vecCons (jetDir s) (jetDirs rest)

theorem jetDirs_cons_zero {n : ℕ} (s : ComplexDerivativeSlot n)
    (rest : List (ComplexDerivativeSlot n)) :
    jetDirs (s :: rest) 0 = jetDir s := by
  simp [jetDirs]

theorem jetDirs_cons_tail {n : ℕ} (s : ComplexDerivativeSlot n)
    (rest : List (ComplexDerivativeSlot n)) :
    Fin.tail (jetDirs (s :: rest)) = jetDirs rest := by
  simp [jetDirs]

theorem jetDirs_cons_succ {n : ℕ} (s : ComplexDerivativeSlot n)
    (rest : List (ComplexDerivativeSlot n)) (i : Fin rest.length) :
    (jetDirs (s :: rest)) i.succ = jetDirs rest i := by
  simp [jetDirs]

/-- The product of basis-direction norms is one. -/
theorem prod_norm_jetDirs {n : ℕ} (w : List (ComplexDerivativeSlot n)) :
    ∏ i, ‖jetDirs w i‖ = 1 := by
  induction w with
  | nil => exact Fin.prod_univ_zero _
  | cons a w ih =>
    show ∏ i : Fin (w.length + 1), ‖jetDirs (a :: w) i‖ = 1
    rw [Fin.prod_univ_succ, jetDirs_cons_zero, norm_jetDir, one_mul]
    simp only [jetDirs_cons_succ]
    exact ih

/-- A directional jet is the iterated derivative applied to its directions.
Requires smoothness on a neighbourhood, obtained from an open set. -/
theorem complexIndependentJet_eq_iteratedFDeriv {n : ℕ} (g : ComplexSpace n → ℂ)
    (w : List (ComplexDerivativeSlot n)) {s : Set (ComplexSpace n)}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) (hs : IsOpen s) :
    ∀ x ∈ s, complexIndependentJet w g x =
      (iteratedFDeriv ℝ w.length g x) (jetDirs w) := by
  induction w with
  | nil =>
    intro x hx
    simp [complexIndependentJet, iteratedFDeriv_zero_apply]
  | cons a w ih =>
    intro y hy
    obtain ⟨j0, b⟩ := a
    have hAt : ContDiffAt ℝ (((w.length + 1 : ℕ)) : WithTop ℕ∞) g y :=
      ((hg.of_le (by simp)).contDiffAt (hs.mem_nhds hy))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length g) y :=
      hAt.differentiableAt_iteratedFDeriv (by
        exact_mod_cast (show w.length < w.length + 1 by omega))
    have hev : (complexIndependentJet w g) =ᶠ[𝓝 y]
        (fun z => (iteratedFDeriv ℝ w.length g z) (jetDirs w)) := by
      filter_upwards [hs.mem_nhds hy] with z hz
      exact ih z hz
    have hm0 : (jetDirs ((j0, b) :: w)) 0 = jetDir (j0, b) := jetDirs_cons_zero _ _
    have htail : Fin.tail (jetDirs ((j0, b) :: w)) = jetDirs w := jetDirs_cons_tail _ _
    have hsucc := hdiff.iteratedFDeriv_succ_apply_left' (m := jetDirs ((j0, b) :: w))
    rw [hm0, htail] at hsucc
    simp only [complexIndependentJet, List.length_cons]
    rw [hev.fderiv_eq, hsucc]
    rfl

/-- Length-`k` directional jets are controlled by the `k`th derivative. -/
theorem directional_of_iteratedFDeriv {n : ℕ} (g : ComplexSpace n → ℂ)
    (w : List (ComplexDerivativeSlot n)) {s : Set (ComplexSpace n)}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) (hs : IsOpen s) {x : ComplexSpace n} (hx : x ∈ s) :
    ‖complexIndependentJet w g x‖ ≤ ‖iteratedFDeriv ℝ w.length g x‖ := by
  rw [complexIndependentJet_eq_iteratedFDeriv g w hg hs x hx]
  calc ‖(iteratedFDeriv ℝ w.length g x) (jetDirs w)‖
      ≤ ‖iteratedFDeriv ℝ w.length g x‖ * ∏ i, ‖jetDirs w i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ w.length g x‖ := by
        rw [prod_norm_jetDirs, mul_one]

/-- Vector length-`k` jets are controlled by the `k`th derivative. -/
theorem directional_of_iteratedFDeriv_vector {n q : ℕ}
    (F : ComplexSpace n → ComplexSpace q)
    (word : List (ComplexDerivativeSlot n)) {s : Set (ComplexSpace n)}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) F s) (hs : IsOpen s) {y : ComplexSpace n} (hy : y ∈ s) :
    ‖complexVectorJet word F y‖ ≤ ‖iteratedFDeriv ℝ word.length F y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have hFj : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z j) s := by
    have hcomp : (fun z => F z j) =
        ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ) ∘ F) := by
      funext z
      rfl
    rw [hcomp]
    exact ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ).contDiff.comp_contDiffOn hg)
  have hle := directional_of_iteratedFDeriv (fun z => F z j) word hFj hs hy
  have hproj_le : ‖(ContinuousLinearMap.proj j :
      (ComplexSpace q →L[ℝ] ℂ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simpa using norm_le_pi_norm x j
  have hAt : ContDiffAt ℝ (⊤ : ℕ∞) F y := hg.contDiffAt (hs.mem_nhds hy)
  have hcomp : ‖iteratedFDeriv ℝ word.length (((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ)) ∘ F) y‖ ≤
      ‖(ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ word.length F y‖ :=
    ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ)).norm_iteratedFDeriv_comp_left hAt (by simp)
  calc ‖complexVectorJet word F y j‖
      = ‖complexIndependentJet word (fun z => F z j) y‖ := rfl
    _ ≤ ‖iteratedFDeriv ℝ word.length (fun z => F z j) y‖ := hle
    _ = ‖iteratedFDeriv ℝ word.length ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ) ∘ F) y‖ := rfl
    _ ≤ ‖(ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ)‖ *
        ‖iteratedFDeriv ℝ word.length F y‖ := hcomp
    _ ≤ 1 * ‖iteratedFDeriv ℝ word.length F y‖ :=
        mul_le_mul_of_nonneg_right hproj_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ word.length F y‖ := one_mul _

/-- Basis application identifies with the word jet, by induction on the order.
Mirrors `complexIndependentJet_eq_iteratedFDeriv` with `List.ofFn` tuples. -/
theorem iteratedFDeriv_basis_apply_eq_jet {n : ℕ} (g : ComplexSpace n → ℂ) :
    ∀ (k : ℕ) (σ : Fin k → ComplexDerivativeSlot n) {s : Set (ComplexSpace n)}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) (hs : IsOpen s) (x : ComplexSpace n) (hx : x ∈ s),
    (iteratedFDeriv ℝ k g x) (fun i => jetDir (σ i))
      = complexIndependentJet (List.ofFn σ) g x := by
  intro k
  induction k with
  | zero =>
    intro σ s hg hs x hx
    have hnil : List.ofFn σ = [] :=
      List.length_eq_zero_iff.mp (by simp)
    rw [hnil]
    simp [complexIndependentJet, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro σ s hg hs x hx
    have hcons : σ = Fin.cons (σ 0) (Fin.tail σ) := (Fin.cons_self_tail σ).symm
    have hofFn : List.ofFn σ = σ 0 :: List.ofFn (Fin.tail σ) := by
      conv_lhs => rw [hcons]
      rw [List.ofFn_cons]
    have hAt : ContDiffAt ℝ (((k + 1 : ℕ)) : WithTop ℕ∞) g x :=
      ((hg.of_le (by simp)).contDiffAt (hs.mem_nhds hx))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x :=
      hAt.differentiableAt_iteratedFDeriv (by
        exact_mod_cast (show k < k + 1 by omega))
    have hev : (fun z => complexIndependentJet (List.ofFn (Fin.tail σ)) g z) =ᶠ[𝓝 x]
        (fun z => (iteratedFDeriv ℝ k g z) (fun i => jetDir ((Fin.tail σ) i))) := by
      filter_upwards [hs.mem_nhds hx] with z hz
      exact (ih (Fin.tail σ) hg hs z hz).symm
    have hsucc := hdiff.iteratedFDeriv_succ_apply_left'
      (m := fun i : Fin (k + 1) => jetDir (σ i))
    have hm0 : (fun i : Fin (k + 1) => jetDir (σ i)) 0 = jetDir (σ 0) := rfl
    have htail : Fin.tail (fun i : Fin (k + 1) => jetDir (σ i))
        = (fun i : Fin k => jetDir ((Fin.tail σ) i)) := by
      funext i
      rfl
    simp only [hm0, htail] at hsucc
    rw [hofFn]
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq, hsucc]
    rfl

/-- A length-`k` word exists over nonempty slots; otherwise the domain is
empty and the order positive. -/
theorem exists_len_word_or_empty {n k : ℕ} :
    (∃ w : List (ComplexDerivativeSlot n), w.length = k) ∨ (n = 0 ∧ 0 < k) := by
  by_cases hn : n = 0
  · subst hn
    by_cases hk : k = 0
    · subst hk
      exact Or.inl ⟨[], rfl⟩
    · exact Or.inr ⟨rfl, Nat.pos_of_ne_zero hk⟩
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    exact Or.inl ⟨List.replicate k ((⟨0, hn0⟩ : Fin n), false), by simp⟩

/-- Higher iterated derivatives vanish on an empty domain. -/
theorem iteratedFDeriv_eq_zero_of_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (F : ComplexSpace 0 → E) (y : ComplexSpace 0) :
    iteratedFDeriv ℝ k F y = 0 := by
  apply ContinuousMultilinearMap.ext
  intro m
  have hm0 : ∀ i, m i = 0 := fun i => Subsingleton.elim _ _
  obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (iteratedFDeriv ℝ k F y).map_coord_zero i0 (hm0 i0)

/-- A scalar iterated derivative is controlled by its length-`k` directional
bounds with an explicit dimension factor. Expands each multilinear argument
in the real basis singletons. -/
theorem iteratedFDeriv_of_directional_scalar {n : ℕ} (g : ComplexSpace n → ℂ)
    (k : ℕ) (J : ℝ)
    {s : Set (ComplexSpace n)} (hs : IsOpen s)
    {y : ComplexSpace n} (hy : y ∈ s)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) g s)
    (hJ : ∀ word : List (ComplexDerivativeSlot n),
      word.length = k → ‖complexIndependentJet word g y‖ ≤ J) :
    ‖iteratedFDeriv ℝ k g y‖ ≤ (2 * (n : ℝ)) ^ k * J := by
  rcases exists_len_word_or_empty (n := n) (k := k) with ⟨w0, hw0⟩ | ⟨hn0, hk0⟩
  · have hJ0 : 0 ≤ J := le_trans (norm_nonneg _) (hJ w0 hw0)
    have hpos : (0 : ℝ) ≤ (2 * (n : ℝ)) ^ k * J :=
      mul_nonneg (pow_nonneg (by positivity) _) hJ0
    refine ContinuousMultilinearMap.opNorm_le_bound hpos fun m => ?_
    have hdecomp : ∀ i : Fin k, m i = ∑ s : ComplexDerivativeSlot n,
        ((if s.2 then ((m i s.1).im) else ((m i s.1).re)) • jetDir s) := by
      intro i
      have h1 : m i = ∑ j : Fin n, ((m i j).re • (Pi.single j (1 : ℂ) : ComplexSpace n)
          + (m i j).im • (Pi.single j Complex.I : ComplexSpace n)) := by
        funext kk
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
        have hre : (m i kk).re • (1 : ℂ) + (m i kk).im • Complex.I = m i kk := by
          simp [Complex.re_add_im]
        have hsum_re : (∑ j : Fin n, (m i j).re • (if kk = j then (1 : ℂ) else (0 : ℂ)))
            = (m i kk).re • (1 : ℂ) := by simp
        have hsum_im : (∑ j : Fin n, (m i j).im • (if kk = j then Complex.I else (0 : ℂ)))
            = (m i kk).im • Complex.I := by simp
        rw [Finset.sum_add_distrib, hsum_re, hsum_im]
        exact hre.symm
      have h2 : (∑ s : ComplexDerivativeSlot n,
          ((if s.2 then ((m i s.1).im) else ((m i s.1).re)) • jetDir s))
          = ∑ j : Fin n, ((m i j).re • (Pi.single j (1 : ℂ) : ComplexSpace n)
            + (m i j).im • (Pi.single j Complex.I : ComplexSpace n)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j _
        simp [jetDir, add_comm]
      rw [h2]
      exact h1
    have hexp : (iteratedFDeriv ℝ k g y) m
        = ∑ σ : Fin k → ComplexDerivativeSlot n,
          (∏ i, (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))
            • (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i)) := by
      have harg : m = fun i => ∑ s : ComplexDerivativeSlot n,
          ((if s.2 then ((m i s.1).im) else ((m i s.1).re)) • jetDir s) :=
        funext fun i => hdecomp i
      conv_lhs => rw [harg]
      rw [(iteratedFDeriv ℝ k g y).map_sum]
      apply Finset.sum_congr rfl
      intro σ _
      exact ContinuousMultilinearMap.map_smul_univ _ _ _
    have hcard : Fintype.card (Fin k → ComplexDerivativeSlot n) = (2 * n) ^ k := by
      rw [Fintype.card_pi_const]
      have hslot : Fintype.card (ComplexDerivativeSlot n) = 2 * n := by
        show Fintype.card (Fin n × Bool) = 2 * n
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      rw [hslot]
    have hterm : ∀ σ : Fin k → ComplexDerivativeSlot n,
        ‖(∏ i, (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))
          • (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖
          ≤ (∏ i, ‖m i‖) * J := by
      intro σ
      have hc : ∀ i : Fin k,
          |(if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re))| ≤ ‖m i‖ := by
        intro i
        obtain ⟨j, b⟩ := σ i
        cases b with
        | true =>
          show |(m i j).im| ≤ ‖m i‖
          calc |(m i j).im| ≤ ‖m i j‖ := Complex.abs_im_le_norm _
            _ ≤ ‖m i‖ := norm_le_pi_norm _ _
        | false =>
          show |(m i j).re| ≤ ‖m i‖
          calc |(m i j).re| ≤ ‖m i j‖ := Complex.abs_re_le_norm _
            _ ≤ ‖m i‖ := norm_le_pi_norm _ _
      have hjet : (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))
          = complexIndependentJet (List.ofFn σ) g y :=
        iteratedFDeriv_basis_apply_eq_jet g k σ hF hs y hy
      have hJw : ‖complexIndependentJet (List.ofFn σ) g y‖ ≤ J :=
        hJ _ (by simp)
      calc ‖(∏ i, (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))
          • (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖
          = ‖(∏ i, (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))‖
            * ‖(iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖ := norm_smul _ _
        _ = (∏ i, |(if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re))|)
            * ‖(iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖ := by
            rw [norm_prod]
            simp_rw [Real.norm_eq_abs]
        _ ≤ (∏ i, ‖m i‖) * J := by
            have hprod : (∏ i, |(if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re))|)
                ≤ (∏ i, ‖m i‖) := by
              have key : ∀ s : Finset (Fin k),
                  (∏ i ∈ s, |(if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re))|)
                  ≤ (∏ i ∈ s, ‖m i‖) := by
                intro s
                induction s using Finset.induction with
                | empty => simp
                | insert a s h ih =>
                  rw [Finset.prod_insert h, Finset.prod_insert h]
                  exact mul_le_mul (hc a) ih
                    (Finset.prod_nonneg (fun i _ => abs_nonneg _))
                    (norm_nonneg _)
              exact key Finset.univ
            have hjet' : ‖(iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖ ≤ J := by
              rw [hjet]
              exact hJw
            exact mul_le_mul hprod hjet' (norm_nonneg _)
              (Finset.prod_nonneg (fun i _ => norm_nonneg _))
    calc ‖(iteratedFDeriv ℝ k g y) m‖ = ‖∑ σ : Fin k → ComplexDerivativeSlot n,
          (∏ i, (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))
            • (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖ := by rw [hexp]
      _ ≤ ∑ σ : Fin k → ComplexDerivativeSlot n, ‖(∏ i,
            (if (σ i).2 then ((m i (σ i).1).im) else ((m i (σ i).1).re)))
            • (iteratedFDeriv ℝ k g y) (fun i => jetDir (σ i))‖ :=
          norm_sum_le _ _
      _ ≤ Finset.univ.card • (((∏ i, ‖m i‖) * J)) :=
          (Finset.univ : Finset (Fin k → ComplexDerivativeSlot n)).sum_le_card_nsmul _ _
            (fun σ _ => hterm σ)
      _ = ((2 * (n : ℝ)) ^ k) * (((∏ i, ‖m i‖) * J)) := by
          rw [nsmul_eq_mul, Finset.card_univ, hcard]
          norm_cast
      _ = (((2 * (n : ℝ)) ^ k) * J) * ∏ i, ‖m i‖ := by ring
  · subst hn0
    have hmap : iteratedFDeriv ℝ k g y = 0 :=
      iteratedFDeriv_eq_zero_of_empty hk0 g y
    rw [hmap, norm_zero]
    have h0 : (2 * ((0 : ℕ) : ℝ)) ^ k = 0 := by
      have hbase : (2 : ℝ) * ((0 : ℕ) : ℝ) = 0 := by simp
      rw [hbase]
      exact zero_pow (ne_of_gt hk0)
    rw [h0, zero_mul]

/-- An iterated derivative is controlled by its length-`k` directional
bounds with an explicit dimension factor. Expands each multilinear
argument in the real basis singletons. -/
theorem iteratedFDeriv_of_directional {n q : ℕ}
    (F : ComplexSpace n → ComplexSpace q)
    (k : ℕ) (J : ℝ)
    {s : Set (ComplexSpace n)} (hs : IsOpen s)
    {y : ComplexSpace n} (hy : y ∈ s)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F s)
    (hJ : ∀ word : List (ComplexDerivativeSlot n),
      word.length = k → ‖complexVectorJet word F y‖ ≤ J) :
    ‖iteratedFDeriv ℝ k F y‖ ≤ (2 * (n : ℝ)) ^ k * J := by
  rcases exists_len_word_or_empty (n := n) (k := k) with ⟨w0, hw0⟩ | ⟨hn0, hk0⟩
  · have hJ0 : 0 ≤ J := le_trans (norm_nonneg _) (hJ w0 hw0)
    have hB : (0 : ℝ) ≤ (2 * (n : ℝ)) ^ k * J :=
      mul_nonneg (pow_nonneg (by positivity) _) hJ0
    have hFy : ContDiffAt ℝ (⊤ : ℕ∞) F y := hF.contDiffAt (hs.mem_nhds hy)
    have hcomp_eq : ∀ j : Fin q,
        (iteratedFDeriv ℝ k ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ) ∘ F) y)
          = (ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k F y) :=
      fun j => (ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ).iteratedFDeriv_comp_left
        hFy (by simp)
    refine ContinuousMultilinearMap.opNorm_le_bound hB fun m => ?_
    have hpi : (0 : ℝ) ≤ ((2 * (n : ℝ)) ^ k * J) * ∏ i, ‖m i‖ :=
      mul_nonneg hB (Finset.prod_nonneg (fun i _ => norm_nonneg _))
    rw [pi_norm_le_iff_of_nonneg hpi]
    intro j
    have hFj : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z j) s := by
      have hcomp : (fun z => F z j) =
          ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ) ∘ F) := by
        funext z
        rfl
      rw [hcomp]
      exact ((ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ).contDiff.comp_contDiffOn hF)
    have hJj : ∀ word : List (ComplexDerivativeSlot n),
        word.length = k → ‖complexIndependentJet word (fun z => F z j) y‖ ≤ J := by
      intro word hw
      calc ‖complexIndependentJet word (fun z => F z j) y‖
          = ‖complexVectorJet word F y j‖ := rfl
        _ ≤ ‖complexVectorJet word F y‖ := norm_le_pi_norm _ _
        _ ≤ J := hJ word hw
    have hscalar := iteratedFDeriv_of_directional_scalar (fun z => F z j) k J hs hy hFj hJj
    have hcomm : ((iteratedFDeriv ℝ k F y) m) j
        = (iteratedFDeriv ℝ k (fun z => F z j) y) m := by
      have hfun : (ContinuousLinearMap.proj j : ComplexSpace q →L[ℝ] ℂ) ∘ F
          = (fun z => F z j) := by
        funext z
        rfl
      have happ := congrArg (fun M => M m) (hcomp_eq j)
      rw [hfun] at happ
      exact happ.symm
    rw [hcomm]
    calc ‖(iteratedFDeriv ℝ k (fun z => F z j) y) m‖
        ≤ ‖iteratedFDeriv ℝ k (fun z => F z j) y‖ * ∏ i, ‖m i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ((2 * (n : ℝ)) ^ k * J) * ∏ i, ‖m i‖ :=
          mul_le_mul_of_nonneg_right hscalar (Finset.prod_nonneg (fun i _ => norm_nonneg _))
  · subst hn0
    have hmap : iteratedFDeriv ℝ k F y = 0 :=
      iteratedFDeriv_eq_zero_of_empty hk0 F y
    rw [hmap, norm_zero]
    have h0 : (2 * ((0 : ℕ) : ℝ)) ^ k = 0 := by
      have hbase : (2 : ℝ) * ((0 : ℕ) : ℝ) = 0 := by simp
      rw [hbase]
      exact zero_pow (ne_of_gt hk0)
    rw [h0, zero_mul]

/-- Independent jets compose by word concatenation (formal induction). Feeds
derivative-packet evaluation bounds at shifted words. -/
theorem complexIndependentJet_append {n : ℕ} (u w : List (ComplexDerivativeSlot n))
    (g : ComplexSpace n → ℂ) (x : ComplexSpace n) :
    complexIndependentJet u (complexIndependentJet w g) x =
      complexIndependentJet (u ++ w) g x := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih =>
    show fderiv ℝ (complexIndependentJet u (complexIndependentJet w g)) x _ =
      fderiv ℝ (complexIndependentJet (u ++ w) g) x _
    have hfun : complexIndependentJet u (complexIndependentJet w g) =
        complexIndependentJet (u ++ w) g := funext ih
    rw [hfun]

#print axioms complexIndependentJet_append

end Hilbert16.ImplicitSymbols
