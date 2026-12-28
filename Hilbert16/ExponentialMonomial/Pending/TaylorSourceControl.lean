import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceSmooth
import Hilbert16.ExponentialMonomial.Pending.SourceControlBinary
import Hilbert16.ExponentialMonomial.Pending.SourceControlExponential
import Hilbert16.ExponentialMonomial.Pending.SourceControlLists
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceOriginalValues
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceControl
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaScope
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaValue
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
import Hilbert16.ExponentialMonomial.SourceFormulaControl
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual Taylor-room control of the finite source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem formulaSourceEnvelope_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {G G' : ℝ} (hGG' : G ≤ G')
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    {word : List (ComplexDerivativeSlot (n + k))} {f : PacketFormula C}
    (h : formulaSourceEnvelope v x word G f) :
    formulaSourceEnvelope v x word G' f := by
  induction f with
  | constant _ => simp only [formulaSourceEnvelope] at h ⊢
  | coordinate _ => simp only [formulaSourceEnvelope] at h ⊢
  | atom _ => simp only [formulaSourceEnvelope] at h ⊢
  | inv _ => simp only [formulaSourceEnvelope] at h ⊢
  | differentiate _ _ => simp only [formulaSourceEnvelope] at h ⊢
  | add f g ihf ihg =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ihf h.1, ihg h.2.1, fun u hu => (h.2.2.1 u hu).trans hGG',
      fun u hu => (h.2.2.2 u hu).trans hGG'⟩
  | exp f ih =>
    simp only [formulaSourceEnvelope] at h ⊢
    exact ⟨ih h.1, fun u hu => (h.2.1 u hu).trans hGG', h.2.2.trans hGG'⟩

private theorem formulaSubJetLogBound_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {G G' : ℝ} (hGG' : G ≤ G')
    {f : PacketFormula C} {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (n + k)} {word : List (ComplexDerivativeSlot (n + k))}
    (h : formulaSubJetLogBound f v x word G) :
    formulaSubJetLogBound f v x word G' :=
  fun u hu => (h u hu).trans hGG'

private theorem sourceFormulaControl_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {G G' : ℝ} (hGG' : G ≤ G')
    {f : PacketFormula C} {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    {x : ComplexSpace (n + k)} {word : List (ComplexDerivativeSlot (n + k))}
    (h : sourceFormulaControl f v x word G) :
    sourceFormulaControl f v x word G' :=
  ⟨formulaSubJetLogBound_mono hGG' h.1, formulaSourceEnvelope_mono hGG' h.2⟩

private theorem sourceFormulaControl_constant
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (c : ℂ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (word : List (ComplexDerivativeSlot (n + k))) :
    sourceFormulaControl (.constant c) v x word (logPlusNorm c) := by
  refine ⟨?_, trivial⟩
  intro u hu
  simp only [PacketFormula.eval]
  have h_bound := subJetBound_const c x word u hu
  unfold logPlusNorm
  have hmax : max 1 ‖complexIndependentJet u (fun _ => c) x‖ ≤ max 1 ‖c‖ :=
    max_le (le_max_left 1 ‖c‖) (h_bound.trans (le_max_right 1 ‖c‖))
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax

private theorem contDiffOn_foldr_mul {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))}
    (hfs : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((fs.foldr PacketFormula.mul (.constant 1)).eval v) U := by
  induction fs with
  | nil =>
    simp only [List.foldr_nil, PacketFormula.eval]
    exact contDiffOn_const
  | cons f fs ih =>
    simp only [List.foldr_cons, PacketFormula.eval]
    exact (hfs f List.mem_cons_self).mul (ih fun g hg => hfs g (List.mem_cons_of_mem f hg))

private theorem contDiffOn_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (fs : List (PacketFormula C)) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))}
    (hfs : ∀ f ∈ fs, ContDiffOn ℝ (⊤ : ℕ∞) (f.eval v) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.sum fs).eval v) U := by
  induction fs with
  | nil =>
    simp only [PacketFormula.sum, List.foldr_nil, PacketFormula.eval]
    exact contDiffOn_const
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval]
    exact (hfs f List.mem_cons_self).add (ih fun g hg => hfs g (List.mem_cons_of_mem f hg))

private theorem logPlusNorm_exp_le {w : ℂ} {B : ℝ} (hB : 0 ≤ B) (hw : w.re ≤ B) :
    logPlusNorm (Complex.exp w) ≤ B := by
  unfold logPlusNorm
  rw [Complex.norm_exp]
  by_cases h0 : 0 ≤ w.re
  · have hge : 1 ≤ Real.exp w.re := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr h0
    rw [max_eq_right hge, Real.log_exp]
    exact hw
  · have hlt : Real.exp w.re < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (lt_of_not_ge h0)
    rw [max_eq_left hlt.le, Real.log_one]
    exact hB

private theorem logPlusNorm_exp_abs_le {w : ℂ} {B : ℝ} (hw : |w.re| ≤ B) :
    logPlusNorm (Complex.exp w) ≤ B :=
  logPlusNorm_exp_le (le_trans (abs_nonneg _) hw) (le_trans (le_abs_self _) hw)

private theorem atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).atoms = fs.flatMap PacketFormula.atoms := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms, List.flatMap_cons]
    rw [← PacketFormula.sum, ih]

private theorem mem_atoms_foldr_mul {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {a : PacketAtom C}
    {fs : List (PacketFormula C)} (hf : ∃ f ∈ fs, a ∈ f.atoms) :
    a ∈ (fs.foldr PacketFormula.mul (.constant 1)).atoms := by
  induction fs with
  | nil =>
    rcases hf with ⟨_, hf, _⟩
    cases hf
  | cons f fs ih =>
    rw [List.foldr_cons]
    rcases hf with ⟨g, hg, ha⟩
    rcases List.mem_cons.mp hg with rfl | hgs
    · simp only [PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.atoms]
      exact List.mem_append_right _ (ih ⟨g, hgs, ha⟩)

private theorem background_mem_sourceTaylorTermFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} (tau : TaylorTerm m band.val) (l : Fin m) :
    PacketAtom.background (C := C) sign band l ∈
      (sourceTaylorTermFormula C sign band tau).atoms := by
  have hpower : PacketAtom.background (C := C) sign band l ∈
      (PacketFormula.mul (.constant (tau.background l : ℂ))
        (.atom (.background sign band l))).atoms := by
    simp only [PacketFormula.atoms, List.nil_append]
    exact List.mem_cons_self
  have hsum : PacketAtom.background (C := C) sign band l ∈
      (PacketFormula.sum (List.ofFn fun i : Fin m =>
        PacketFormula.mul (.constant (tau.background i : ℂ))
          (.atom (.background sign band i)))).atoms := by
    rw [atoms_sum]
    exact List.mem_flatMap.mpr ⟨_, List.mem_ofFn.mpr ⟨l, rfl⟩, hpower⟩
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.atoms]
  exact List.mem_append_left _ (List.mem_append_right _ hsum)

private theorem factor_mem_sourceTaylorTermFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {tau : TaylorTerm m band.val} {p : Fin m × Space band.val}
    (hp : p ∈ tau.factors) :
    PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      (sourceTaylorTermFormula C sign band tau).atoms := by
  have hone : PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      (PacketFormula.atom (.backgroundRaw p.1 sign ⟨band.castSucc, p.2⟩)).atoms := by
    simp only [PacketFormula.atoms]
    exact List.mem_cons_self
  have hfold : PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      ((tau.factors.map fun f =>
        PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
          PacketFormula.mul (.constant 1)).atoms :=
    mem_atoms_foldr_mul ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hone⟩
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.atoms]
  exact List.mem_append_left _ (List.mem_append_left _ hfold)

private theorem background_mem_sourceTaylorSeriesFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)} (hne : terms ≠ [])
    (l : Fin m) :
    PacketAtom.background (C := C) sign band l ∈
      (sourceTaylorSeriesFormula C sign band terms).atoms := by
  obtain ⟨tau, htau⟩ := List.exists_mem_of_ne_nil terms hne
  rw [sourceTaylorSeriesFormula, atoms_sum]
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨tau, htau, rfl⟩,
    background_mem_sourceTaylorTermFormula tau l⟩

private theorem factor_mem_sourceTaylorSeriesFormula {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {sign : Bool}
    {band : Fin m} {terms : List (TaylorTerm m band.val)} {tau : TaylorTerm m band.val}
    (htau : tau ∈ terms) {p : Fin m × Space band.val} (hp : p ∈ tau.factors) :
    PacketAtom.backgroundRaw (C := C) p.1 sign ⟨band.castSucc, p.2⟩ ∈
      (sourceTaylorSeriesFormula C sign band terms).atoms := by
  rw [sourceTaylorSeriesFormula, atoms_sum]
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨tau, htau, rfl⟩,
    factor_mem_sourceTaylorTermFormula hp⟩

private theorem formula_sum_ofFn_mul_atom_re {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (c : Fin m → ℕ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (atoms : Fin m → PacketAtom C) (x : ComplexSpace (n + k)) :
    ((PacketFormula.sum (List.ofFn fun l : Fin m =>
      PacketFormula.mul (.constant (c l : ℂ)) (.atom (atoms l)))).eval v x).re =
      ∑ l : Fin m, (c l : ℝ) * (v (atoms l) x).re := by
  rw [formula_sum_eval, List.map_ofFn, List.sum_ofFn, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : ((c l : ℂ) * v (atoms l) x).re = (c l : ℝ) * (v (atoms l) x).re := by
    have : (c l : ℂ) = ((c l : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have heval : (((fun f : PacketFormula C => f.eval v x) ∘
      (fun l => PacketFormula.mul (.constant (c l : ℂ)) (.atom (atoms l)))) l).re =
      ((c l : ℂ) * v (atoms l) x).re := rfl
  rw [heval, hc]

private theorem le_foldr_max_zero {xs : List ℝ} {a : ℝ} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem le_foldr_max_zero_nat {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem sum_filter_finRange {m : ℕ} {M : Type*} [AddCommMonoid M]
    (p : Fin m → Prop) [DecidablePred p] (f : Fin m → M) :
    (((List.finRange m).filter fun i => decide (p i)).map f).sum =
      ∑ i ∈ Finset.univ.filter p, f i := by
  have hnodup : ((List.finRange m).filter fun i => decide (p i)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.sum_toFinset f hnodup]
  refine congrArg (Finset.sum · f) ?_
  ext i
  simp [decide_eq_true_eq]

private theorem formula_sum_filter_rate_re_abs_le {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (band : Fin m) (rate : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (scale : Fin m → ℂ)
    (hscale : ∀ l : Fin m, band ≤ l → (sourceScaleFormula C sign band l).eval v x = scale l)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ l : Fin m, band ≤ l → |(scale l).re| ≤ Y) :
    |((PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
      fun l => PacketFormula.mul (.constant (-(rate l : ℂ))) (sourceScaleFormula C sign band l))).eval v x).re| ≤
      (∑ l : Fin m, |rate l|) * Y := by
  rw [formula_sum_eval, List.map_map]
  have h_sum := sum_filter_finRange (fun l : Fin m => band ≤ l)
    ((fun f : PacketFormula C => f.eval v x) ∘
      fun l => PacketFormula.mul (.constant (-(rate l : ℂ))) (sourceScaleFormula C sign band l))
  rw [h_sum, Complex.re_sum]
  have h_term_re : ∀ l ∈ Finset.univ.filter (fun l : Fin m => band ≤ l),
      (((fun f : PacketFormula C => f.eval v x) ∘
        (fun l => PacketFormula.mul (.constant (-(rate l : ℂ))) (sourceScaleFormula C sign band l))) l).re =
      (-(rate l : ℝ)) * (scale l).re := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have h_eval : ((PacketFormula.mul (.constant (-(rate l : ℂ))) (sourceScaleFormula C sign band l)).eval v x).re =
        (-(rate l : ℝ)) * (scale l).re := by
      dsimp only [PacketFormula.eval]
      rw [hscale l hl.2, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
      ring
    exact h_eval
  rw [Finset.sum_congr rfl h_term_re]
  have h_abs := Finset.abs_sum_le_sum_abs (fun l => (-(rate l : ℝ)) * (scale l).re)
    (Finset.univ.filter (fun l : Fin m => band ≤ l))
  refine h_abs.trans ?_
  have h_le_filt : ∑ l ∈ Finset.univ.filter (fun l : Fin m => band ≤ l), |(-(rate l : ℝ)) * (scale l).re| ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => band ≤ l), |rate l| * Y := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_filter] at hl
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hY l hl.2) (abs_nonneg _)
  refine h_le_filt.trans ?_
  have h_sub : ∑ l ∈ Finset.univ.filter (fun l : Fin m => band ≤ l), |rate l| * Y ≤
      ∑ l ∈ Finset.univ, |rate l| * Y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro l _ _
    exact mul_nonneg (abs_nonneg _) hY0
  exact h_sub.trans (le_of_eq (Finset.sum_mul _ _ _).symm)

private theorem control_step_absorb {K A t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t) :
    K * (A * t + 1) ≤ (K * (A + 1)) * t := by
  have h : A * t + 1 ≤ (A + 1) * t := by
    calc
      A * t + 1 ≤ A * t + t := by linarith
      _ = (A + 1) * t := by ring
  calc
    K * (A * t + 1) ≤ K * ((A + 1) * t) := mul_le_mul_of_nonneg_left h hK
    _ = (K * (A + 1)) * t := by ring

private theorem control_exp_absorb {K A B t : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t) :
    K * (A * t + B * t + 1) ≤ (K * (A + B + 1)) * t := by
  have h : A * t + B * t + 1 ≤ (A + B + 1) * t := by
    calc
      A * t + B * t + 1 ≤ A * t + B * t + t := by linarith
      _ = (A + B + 1) * t := by ring
  calc
    K * (A * t + B * t + 1) ≤ K * ((A + B + 1) * t) := mul_le_mul_of_nonneg_left h hK
    _ = (K * (A + B + 1)) * t := by ring

private def termCoeffBound {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  (terms.map (fun τ => logPlusNorm τ.coeff)).foldr max 0

private def termBgSumBound {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  (terms.map (fun τ => ∑ l : Fin m, (τ.background l : ℝ))).foldr max 0

private def termRateSumBound {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  (terms.map (fun τ => ∑ l : Fin m, |τ.rate l|)).foldr max 0

private def termBgAtomBound {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  (terms.flatMap (fun τ => (List.finRange m).map (fun l => logPlusNorm (τ.background l : ℂ)))).foldr max 0

private def termRateAtomBound {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  (terms.flatMap (fun τ => (List.finRange m).map (fun l => logPlusNorm (-(τ.rate l : ℂ))))).foldr max 0

private def termMaxFactors {m d : ℕ} (terms : List (TaylorTerm m d)) : ℕ :=
  (terms.map (fun τ => τ.factors.length)).foldr max 0

private theorem le_mul_self_of_ge_one {K t : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) : K ≤ K * t := by
  have : 0 ≤ K := zero_le_one.trans hK
  simpa using le_mul_of_one_le_right this ht

private def termK_A {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  max 1 (termCoeffBound terms + 1)

private def termK_B (K_fac : ℝ) : ℝ :=
  max 1 (K_fac * 2)

private def termK_AB_in {m d : ℕ} (K_fac : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  max (termK_A terms) (termK_B K_fac)

private def termK_AB {m d : ℕ} (K_bin K_fac : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_bin * (termK_AB_in K_fac terms + 1)

private def termK_C_in {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  max 1 (termBgAtomBound terms + 1)

private def termK_C_prod {m d : ℕ} (K_bin : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_bin * (termK_C_in terms + 1)

private def termK_C_sum {m d : ℕ} (K_m K_bin : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_m * (termK_C_prod K_bin terms + 1)

private def termK_C_exp_val {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  max 1 (termBgSumBound terms)

private def termK_C {m d : ℕ} (K_exp K_m K_bin : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_exp * (termK_C_sum K_m K_bin terms + termK_C_exp_val terms + 1)

private def termK_ABC_in {m d : ℕ} (K_bin K_exp K_m K_fac : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  max (termK_AB K_bin K_fac terms) (termK_C K_exp K_m K_bin terms)

private def termK_ABC {m d : ℕ} (K_bin K_exp K_m K_fac : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_bin * (termK_ABC_in K_bin K_exp K_m K_fac terms + 1)

private def termK_D_in {m d : ℕ} (K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  max K_scale (termRateAtomBound terms + 1)

private def termK_D_prod {m d : ℕ} (K_bin K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_bin * (termK_D_in K_scale terms + 1)

private def termK_D_sum {m d : ℕ} (K_m K_bin K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_m * (termK_D_prod K_bin K_scale terms + 1)

private def termK_D_exp_val {m d : ℕ} (terms : List (TaylorTerm m d)) : ℝ :=
  max 1 (termRateSumBound terms)

private def termK_D {m d : ℕ} (K_exp K_m K_bin K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_exp * (termK_D_sum K_m K_bin K_scale terms + termK_D_exp_val terms + 1)

private def termK_term_in {m d : ℕ} (K_bin K_exp K_m K_fac K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  max (termK_ABC K_bin K_exp K_m K_fac terms) (termK_D K_exp K_m K_bin K_scale terms)

private def termK_term {m d : ℕ} (K_bin K_exp K_m K_fac K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  K_bin * (termK_term_in K_bin K_exp K_m K_fac K_scale terms + 1)

private def seriesK_final {m d : ℕ} (K_sum K_bin K_exp K_m K_fac K_scale : ℝ) (terms : List (TaylorTerm m d)) : ℝ :=
  max 1 (K_sum * (termK_term K_bin K_exp K_m K_fac K_scale terms + 1))

private lemma termK_AB_in_nonneg {m d : ℕ} (K_fac : ℝ) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_AB_in K_fac terms := by
  dsimp [termK_AB_in, termK_A]
  exact le_trans zero_le_one (le_trans (le_max_left 1 _) (le_max_left _ _))

private lemma termK_AB_nonneg {m d : ℕ} (K_bin K_fac : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_AB K_bin K_fac terms := by
  dsimp [termK_AB]
  have : 0 ≤ termK_AB_in K_fac terms + 1 := by linarith [termK_AB_in_nonneg K_fac terms]
  exact mul_nonneg (le_trans zero_le_one hK_bin) this

private lemma termK_C_in_nonneg {m d : ℕ} (terms : List (TaylorTerm m d)) :
    0 ≤ termK_C_in terms := by
  dsimp [termK_C_in]
  exact le_trans zero_le_one (le_max_left 1 _)

private lemma termK_C_prod_nonneg {m d : ℕ} (K_bin : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_C_prod K_bin terms := by
  dsimp [termK_C_prod]
  have : 0 ≤ termK_C_in terms + 1 := by linarith [termK_C_in_nonneg terms]
  exact mul_nonneg (le_trans zero_le_one hK_bin) this

private lemma termK_C_sum_nonneg {m d : ℕ} (K_m K_bin : ℝ) (hK_m : 1 ≤ K_m) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_C_sum K_m K_bin terms := by
  dsimp [termK_C_sum]
  have : 0 ≤ termK_C_prod K_bin terms + 1 := by linarith [termK_C_prod_nonneg K_bin hK_bin terms]
  exact mul_nonneg (le_trans zero_le_one hK_m) this

private lemma termK_C_exp_val_nonneg {m d : ℕ} (terms : List (TaylorTerm m d)) :
    0 ≤ termK_C_exp_val terms := by
  dsimp [termK_C_exp_val]
  exact le_trans zero_le_one (le_max_left 1 _)

private lemma termK_ABC_in_nonneg {m d : ℕ} (K_bin K_exp K_m K_fac : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_ABC_in K_bin K_exp K_m K_fac terms := by
  dsimp [termK_ABC_in]
  exact le_trans (termK_AB_nonneg K_bin K_fac hK_bin terms) (le_max_left _ _)

private lemma termK_ABC_nonneg {m d : ℕ} (K_bin K_exp K_m K_fac : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_ABC K_bin K_exp K_m K_fac terms := by
  dsimp [termK_ABC]
  have : 0 ≤ termK_ABC_in K_bin K_exp K_m K_fac terms + 1 := by
    linarith [termK_ABC_in_nonneg K_bin K_exp K_m K_fac hK_bin terms]
  exact mul_nonneg (le_trans zero_le_one hK_bin) this

private lemma termK_D_in_nonneg {m d : ℕ} (K_scale : ℝ) (hK_scale : 1 ≤ K_scale) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_D_in K_scale terms := by
  dsimp [termK_D_in]
  exact le_trans zero_le_one (le_trans hK_scale (le_max_left _ _))

private lemma termK_D_prod_nonneg {m d : ℕ} (K_bin K_scale : ℝ) (hK_bin : 1 ≤ K_bin) (hK_scale : 1 ≤ K_scale) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_D_prod K_bin K_scale terms := by
  dsimp [termK_D_prod]
  have : 0 ≤ termK_D_in K_scale terms + 1 := by linarith [termK_D_in_nonneg K_scale hK_scale terms]
  exact mul_nonneg (le_trans zero_le_one hK_bin) this

private lemma termK_D_sum_nonneg {m d : ℕ} (K_m K_bin K_scale : ℝ) (hK_m : 1 ≤ K_m) (hK_bin : 1 ≤ K_bin) (hK_scale : 1 ≤ K_scale) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_D_sum K_m K_bin K_scale terms := by
  dsimp [termK_D_sum]
  have : 0 ≤ termK_D_prod K_bin K_scale terms + 1 := by linarith [termK_D_prod_nonneg K_bin K_scale hK_bin hK_scale terms]
  exact mul_nonneg (le_trans zero_le_one hK_m) this

private lemma termK_D_exp_val_nonneg {m d : ℕ} (terms : List (TaylorTerm m d)) :
    0 ≤ termK_D_exp_val terms := by
  dsimp [termK_D_exp_val]
  exact le_trans zero_le_one (le_max_left 1 _)

private lemma termK_term_in_nonneg {m d : ℕ} (K_bin K_exp K_m K_fac K_scale : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_term_in K_bin K_exp K_m K_fac K_scale terms := by
  dsimp [termK_term_in]
  exact le_trans (termK_ABC_nonneg K_bin K_exp K_m K_fac hK_bin terms) (le_max_left _ _)

private lemma termK_term_nonneg {m d : ℕ} (K_bin K_exp K_m K_fac K_scale : ℝ) (hK_bin : 1 ≤ K_bin) (terms : List (TaylorTerm m d)) :
    0 ≤ termK_term K_bin K_exp K_m K_fac K_scale terms := by
  dsimp [termK_term]
  have : 0 ≤ termK_term_in K_bin K_exp K_m K_fac K_scale terms + 1 := by
    linarith [termK_term_in_nonneg K_bin K_exp K_m K_fac K_scale hK_bin terms]
  exact mul_nonneg (le_trans zero_le_one hK_bin) this

private abbrev sourceTaylorAB {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) : PacketFormula C :=
  .mul (.constant tau.coeff)
    ((tau.factors.map fun f =>
      PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
        PacketFormula.mul (.constant 1))

private abbrev sourceTaylorC {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) : PacketFormula C :=
  .exp (PacketFormula.sum (List.ofFn fun l : Fin m =>
    PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l))))

private abbrev sourceTaylorABC {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m) (tau : TaylorTerm m band.val) : PacketFormula C :=
  .mul (sourceTaylorAB C sign band tau) (sourceTaylorC C sign band tau)

/-- Split the empty term list first. Otherwise originalValues identifies all
current backgrounds throughout S.domain. Apply the triangular control at
depth m to every retained scale. Compose the unchanged factor list, background
exponential and tail monomial with the binary/list/exponential control rules.
The two exponential VALUE bounds use the supplied upper real background bound
M and absolute real retained-scale bound Y. The finite term list fixes all
coefficients and rates before the room or family member is chosen.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
theorem sourceTaylorSeriesFormula_control {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (sign : Bool) (band : Fin m) (terms : List (TaylorTerm m band.val)) (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (S : TaylorRoom C sign band terms) (V : TaylorSourceRealization S)
        (x : ComplexSpace (n + k)), x ∈ S.domain →
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (G Y M : ℝ), 0 ≤ G → 0 ≤ Y → 0 ≤ M →
      (∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
        formulaSubJetLogBound (.atom a) V.valuation x word G) →
      (∀ l : Fin m, ((C.background sign band l).value (S.room.background l) x).re ≤ M) →
      (∀ l : Fin m, band ≤ l →
        |(S.room.scaleValue l x).re| + logPlusNorm (S.room.scaleValue l x) ≤ Y) →
        sourceFormulaControl (sourceTaylorSeriesFormula C sign band terms) V.valuation x word
          (K * (G + Y + M + 1)) := by
  by_cases hterms : terms = []
  · subst hterms
    refine ⟨1, le_rfl, ?_⟩
    intro S V x hx word hw G Y M hG hY hM hatoms hbg hscale
    have hzero := sourceFormulaControl_constant 0 V.valuation x word
    simp only [sourceTaylorSeriesFormula, List.map_nil, PacketFormula.sum, List.foldr_nil]
    have hlog0 : logPlusNorm (0 : ℂ) = 0 := by
      unfold logPlusNorm
      rw [norm_zero, max_eq_left zero_le_one, Real.log_one]
    rw [hlog0] at hzero
    have hnonneg : 0 ≤ 1 * (G + Y + M + 1) := by
      have : 0 ≤ G + Y + M + 1 := by linarith
      linarith
    exact sourceFormulaControl_mono hnonneg hzero
  · obtain ⟨K_tri, hK_tri, h_tri⟩ := triangularSourceScaleFormula_control C sign band N m
    obtain ⟨K_bin, hK_bin, h_bin⟩ := sourceFormulaControl_binary (C := C) N
    obtain ⟨K_exp, hK_exp, h_exp⟩ := sourceFormulaControl_exp (C := C) N
    obtain ⟨K_sum, hK_sum, h_sum⟩ := sourceFormulaControl_lists (C := C) N terms.length
    obtain ⟨K_m, hK_m, h_m⟩ := sourceFormulaControl_lists (C := C) N m
    obtain ⟨K_fac, hK_fac, h_fac⟩ := sourceFormulaControl_lists (C := C) N (termMaxFactors terms)
    refine ⟨seriesK_final K_sum K_bin K_exp K_m K_fac K_tri terms, le_max_left 1 _, ?_⟩
    intro S V x hx word hw G Y M hG hY hM hatoms hbg hscale
    set t := G + Y + M + 1 with htdef
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : 1 ≤ t := by dsimp [t]; linarith
    have hGt : G ≤ t := by dsimp [t]; linarith
    have hYt : Y ≤ t := by dsimp [t]; linarith
    have hMt : M ≤ t := by dsimp [t]; linarith
    have hbgEq : ∀ l : Fin m, Set.EqOn (V.valuation (.background sign band l))
        ((C.background sign band l).value (S.room.background l)) S.domain :=
      (V.originalValues S).1 hterms
    have h_scale_ctrl : ∀ l : Fin m, band ≤ l →
        sourceFormulaControl (sourceScaleFormula C sign band l) V.valuation x word (K_tri * t) := by
      intro l hl
      have h_tri_app := h_tri S.room S.domain S.domain_open (fun y hy => ((S.mem_domain y).mp hy).1)
        V.valuation (fun q => hbgEq q) x hx word hw G Y hG hY
        (fun q => hatoms (.background sign band q) (background_mem_sourceTaylorSeriesFormula hterms q))
        (fun q hq => by
          have := hscale q hq
          have h_abs_nn : 0 ≤ |(S.room.scaleValue q x).re| := abs_nonneg _
          linarith)
        l hl (Nat.sub_le m l.val)
      have h_sub_le : G + Y + 1 ≤ t := by dsimp [t]; linarith
      have h_le : K_tri * (G + Y + 1) ≤ K_tri * t :=
        mul_le_mul_of_nonneg_left h_sub_le (le_trans zero_le_one hK_tri)
      exact sourceFormulaControl_mono h_le h_tri_app
    have h_scale_smooth : ∀ l : Fin m,
        ContDiffOn ℝ (⊤ : ℕ∞) ((sourceScaleFormula C sign band l).eval V.valuation) S.domain := by
      intro l
      refine formulaSourceSmooth (sourceScaleFormula C sign band l) V.valuation
        (triangularSourceScaleFormula_scope C sign band m l).1 ?_
      intro a ha
      obtain ⟨q, _, rfl⟩ := (triangularSourceScaleFormula_scope C sign band m l).2 a ha
      exact V.smooth _ (background_mem_sourceTaylorSeriesFormula hterms q)
    have h_term_smooth : ∀ tau ∈ terms,
        ContDiffOn ℝ (⊤ : ℕ∞) ((sourceTaylorTermFormula C sign band tau).eval V.valuation) S.domain := by
      intro tau htau
      have h_sm_const : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.constant tau.coeff).eval V.valuation) S.domain := by
        simp only [PacketFormula.eval]; exact contDiffOn_const
      have h_sm_fac : ContDiffOn ℝ (⊤ : ℕ∞)
          (((tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
              PacketFormula.mul (.constant 1)).eval V.valuation) S.domain := by
        apply contDiffOn_foldr_mul
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨p, hp, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact V.smooth _ (factor_mem_sourceTaylorSeriesFormula htau hp)
      have h_sm_bg_inner : ContDiffOn ℝ (⊤ : ℕ∞)
          ((PacketFormula.sum (List.ofFn fun l : Fin m =>
            PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l)))).eval V.valuation) S.domain := by
        apply contDiffOn_sum
        intro f hf
        rw [List.mem_ofFn] at hf
        obtain ⟨l, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact contDiffOn_const.mul (V.smooth _ (background_mem_sourceTaylorSeriesFormula hterms l))
      have h_sm_bg : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorC C sign band tau).eval V.valuation) S.domain :=
        h_sm_bg_inner.cexp
      have h_sm_rate_inner : ContDiffOn ℝ (⊤ : ℕ∞)
          ((PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l))).eval V.valuation) S.domain := by
        apply contDiffOn_sum
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨l, _, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact contDiffOn_const.mul (h_scale_smooth l)
      have h_sm_rate : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceBandMonomialFormula C sign band tau.rate).eval V.valuation) S.domain := by
        unfold sourceBandMonomialFormula
        simp only [PacketFormula.eval]
        exact h_sm_rate_inner.cexp
      have h_sm_AB : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorAB C sign band tau).eval V.valuation) S.domain :=
        h_sm_const.mul h_sm_fac
      have h_sm_ABC : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorABC C sign band tau).eval V.valuation) S.domain :=
        h_sm_AB.mul h_sm_bg
      exact h_sm_ABC.mul h_sm_rate
    have h_term_ctrl : ∀ tau ∈ terms,
        sourceFormulaControl (sourceTaylorTermFormula C sign band tau) V.valuation x word
          (termK_term K_bin K_exp K_m K_fac K_tri terms * t) := by
      intro tau htau
      have h_sm_const : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.constant tau.coeff).eval V.valuation) S.domain := by
        simp only [PacketFormula.eval]; exact contDiffOn_const
      have h_sm_fac : ContDiffOn ℝ (⊤ : ℕ∞)
          (((tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
              PacketFormula.mul (.constant 1)).eval V.valuation) S.domain := by
        apply contDiffOn_foldr_mul
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨p, hp, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact V.smooth _ (factor_mem_sourceTaylorSeriesFormula htau hp)
      have h_sm_bg_inner : ContDiffOn ℝ (⊤ : ℕ∞)
          ((PacketFormula.sum (List.ofFn fun l : Fin m =>
            PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l)))).eval V.valuation) S.domain := by
        apply contDiffOn_sum
        intro f hf
        rw [List.mem_ofFn] at hf
        obtain ⟨l, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact contDiffOn_const.mul (V.smooth _ (background_mem_sourceTaylorSeriesFormula hterms l))
      have h_sm_bg : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorC C sign band tau).eval V.valuation) S.domain :=
        h_sm_bg_inner.cexp
      have h_sm_rate_inner : ContDiffOn ℝ (⊤ : ℕ∞)
          ((PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l))).eval V.valuation) S.domain := by
        apply contDiffOn_sum
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨l, _, rfl⟩ := hf
        simp only [PacketFormula.eval]
        exact contDiffOn_const.mul (h_scale_smooth l)
      have h_sm_rate : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceBandMonomialFormula C sign band tau.rate).eval V.valuation) S.domain := by
        unfold sourceBandMonomialFormula
        simp only [PacketFormula.eval]
        exact h_sm_rate_inner.cexp
      have h_sm_AB : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorAB C sign band tau).eval V.valuation) S.domain :=
        h_sm_const.mul h_sm_fac
      have h_sm_ABC : ContDiffOn ℝ (⊤ : ℕ∞)
          ((sourceTaylorABC C sign band tau).eval V.valuation) S.domain :=
        h_sm_AB.mul h_sm_bg
      have h_ctrl_A : sourceFormulaControl (.constant tau.coeff) V.valuation x word (termK_A terms * t) := by
        have hc := sourceFormulaControl_constant tau.coeff V.valuation x word
        have hle : logPlusNorm tau.coeff ≤ termCoeffBound terms :=
          le_foldr_max_zero (List.mem_map.mpr ⟨tau, htau, rfl⟩)
        have h1 : termCoeffBound terms ≤ termCoeffBound terms + 1 := by linarith
        have h2 : termCoeffBound terms + 1 ≤ termK_A terms := le_max_right 1 _
        have h3 : termK_A terms ≤ termK_A terms * t := le_mul_self_of_ge_one (le_max_left 1 _) ht1
        exact sourceFormulaControl_mono (hle.trans (h1.trans (h2.trans h3))) hc
      have h_ctrl_B : sourceFormulaControl
          ((tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩)).foldr
              PacketFormula.mul (.constant 1)) V.valuation x word (termK_B K_fac * t) := by
        have hlen : (tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩)).length ≤ (termMaxFactors terms) := by
          simp only [List.length_map]
          exact le_foldr_max_zero_nat (List.mem_map.mpr ⟨tau, htau, rfl⟩)
        have hsm : ∀ f ∈ tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩),
            ContDiffOn ℝ (⊤ : ℕ∞) (f.eval V.valuation) S.domain := by
          intro f hf
          rw [List.mem_map] at hf
          obtain ⟨p, hp, rfl⟩ := hf
          simp only [PacketFormula.eval]
          exact V.smooth _ (factor_mem_sourceTaylorSeriesFormula htau hp)
        have hatom_ctrl : ∀ f ∈ tau.factors.map fun f =>
            PacketFormula.atom (.backgroundRaw (C := C) f.1 sign ⟨band.castSucc, f.2⟩),
            sourceFormulaControl f V.valuation x word t := by
          intro f hf
          rw [List.mem_map] at hf
          obtain ⟨p, hp, rfl⟩ := hf
          refine ⟨fun u hu => ?_, trivial⟩
          have hsub := hatoms (.backgroundRaw p.1 sign ⟨band.castSucc, p.2⟩)
            (factor_mem_sourceTaylorSeriesFormula htau hp) u hu
          exact hsub.trans hGt
        have hlists := (h_fac _ hlen V.valuation S.domain S.domain_open hsm x hx word hw t ht0 hatom_ctrl).2
        have hB_le : K_fac * (t + 1) ≤ termK_B K_fac * t := by
          have h1 : t + 1 ≤ 2 * t := by linarith
          have h2 : K_fac * (2 * t) = (K_fac * 2) * t := by ring
          have h3 : K_fac * 2 ≤ termK_B K_fac := le_max_right 1 _
          have h4 : (K_fac * 2) * t ≤ termK_B K_fac * t :=
            mul_le_mul_of_nonneg_right h3 ht0
          linarith [mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hK_fac)]
        exact sourceFormulaControl_mono hB_le hlists
      have h_ctrl_AB : sourceFormulaControl (sourceTaylorAB C sign band tau)
          V.valuation x word (termK_AB K_bin K_fac terms * t) := by
        have hA_in : termK_A terms * t ≤ termK_AB_in K_fac terms * t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
        have hB_in : termK_B K_fac * t ≤ termK_AB_in K_fac terms * t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
        have hbin := (h_bin (.constant tau.coeff) _ V.valuation S.domain S.domain_open
          h_sm_const h_sm_fac x hx word hw (termK_AB_in K_fac terms * t)
          (mul_nonneg (termK_AB_in_nonneg K_fac terms) ht0) (sourceFormulaControl_mono hA_in h_ctrl_A)
          (sourceFormulaControl_mono hB_in h_ctrl_B)).2
        have hAB_absorb := control_step_absorb (le_trans zero_le_one hK_bin) ht1 (A := termK_AB_in K_fac terms)
        exact sourceFormulaControl_mono hAB_absorb hbin
      have h_ctrl_C : sourceFormulaControl (sourceTaylorC C sign band tau)
          V.valuation x word (termK_C K_exp K_m K_bin terms * t) := by
        have h_prod_ctrl : ∀ l : Fin m,
            sourceFormulaControl (.mul (.constant (tau.background l : ℂ))
              (.atom (.background sign band l))) V.valuation x word (termK_C_prod K_bin terms * t) := by
          intro l
          have h_sm_c : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.constant (tau.background l : ℂ)).eval V.valuation) S.domain := by
            simp only [PacketFormula.eval]; exact contDiffOn_const
          have h_sm_a : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.atom (PacketAtom.background sign band l)).eval V.valuation) S.domain := by
            simp only [PacketFormula.eval]; exact V.smooth _ (background_mem_sourceTaylorSeriesFormula hterms l)
          have h_atom : formulaSubJetLogBound (.atom (.background sign band l)) V.valuation x word t :=
            fun u hu => (hatoms (.background sign band l) (background_mem_sourceTaylorSeriesFormula hterms l) u hu).trans hGt
          have h_ctrl_atom : sourceFormulaControl (.atom (.background sign band l)) V.valuation x word (termK_C_in terms * t) := by
            refine ⟨fun u hu => (h_atom u hu).trans ?_, trivial⟩
            have h1 : (1 : ℝ) ≤ termK_C_in terms := le_max_left 1 _
            have h2 : 1 * t ≤ termK_C_in terms * t := mul_le_mul_of_nonneg_right h1 ht0
            linarith
          have h_const := sourceFormulaControl_constant (tau.background l : ℂ) V.valuation x word
          have h_bg_atom_le : logPlusNorm (tau.background l : ℂ) ≤ termBgAtomBound terms := by
            have hmem : logPlusNorm (tau.background l : ℂ) ∈ (terms.flatMap fun τ => (List.finRange m).map fun i => logPlusNorm (τ.background i : ℂ)) := by
              rw [List.mem_flatMap]
              exact ⟨tau, htau, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
            exact le_foldr_max_zero hmem
          have h_ctrl_c : sourceFormulaControl (.constant (tau.background l : ℂ)) V.valuation x word (termK_C_in terms * t) := by
            have h1 : termBgAtomBound terms ≤ termBgAtomBound terms + 1 := by linarith
            have h2 : termBgAtomBound terms + 1 ≤ termK_C_in terms := le_max_right 1 _
            have h3 : termK_C_in terms ≤ termK_C_in terms * t := le_mul_self_of_ge_one (le_max_left 1 _) ht1
            exact sourceFormulaControl_mono (h_bg_atom_le.trans (h1.trans (h2.trans h3))) h_const
          have hbin := (h_bin (.constant (tau.background l : ℂ)) (.atom (.background sign band l))
            V.valuation S.domain S.domain_open h_sm_c h_sm_a x hx word hw (termK_C_in terms * t)
            (mul_nonneg (termK_C_in_nonneg terms) ht0) h_ctrl_c h_ctrl_atom).2
          have hC_prod_absorb := control_step_absorb (le_trans zero_le_one hK_bin) ht1 (A := termK_C_in terms)
          exact sourceFormulaControl_mono hC_prod_absorb hbin
        have h_sum_ctrl := (h_m (List.ofFn fun l : Fin m =>
          PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l)))
          (by simp) V.valuation S.domain S.domain_open
          (by
            intro f hf
            rw [List.mem_ofFn] at hf
            obtain ⟨l, rfl⟩ := hf
            simp only [PacketFormula.eval]
            exact contDiffOn_const.mul (V.smooth _ (background_mem_sourceTaylorSeriesFormula hterms l)))
          x hx word hw (termK_C_prod K_bin terms * t) (mul_nonneg (termK_C_prod_nonneg K_bin hK_bin terms) ht0) (by
            intro f hf
            rw [List.mem_ofFn] at hf
            obtain ⟨l, rfl⟩ := hf
            exact h_prod_ctrl l)).1
        have h_sum_mono : sourceFormulaControl (PacketFormula.sum (List.ofFn fun l : Fin m =>
            PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l))))
            V.valuation x word (termK_C_sum K_m K_bin terms * t) := by
          have hC_sum_absorb := control_step_absorb (le_trans zero_le_one hK_m) ht1 (A := termK_C_prod K_bin terms)
          exact sourceFormulaControl_mono hC_sum_absorb h_sum_ctrl
        have h_exp_val : logPlusNorm (Complex.exp ((PacketFormula.sum (List.ofFn fun l : Fin m =>
            PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l)))).eval V.valuation x)) ≤
            termK_C_exp_val terms * t := by
          have hre := formula_sum_ofFn_mul_atom_re tau.background V.valuation (fun l => .background sign band l) x
          have h_bg_re : ((PacketFormula.sum (List.ofFn fun l : Fin m =>
              PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l)))).eval V.valuation x).re ≤
              (∑ l : Fin m, (tau.background l : ℝ)) * M := by
            rw [hre]
            have h_terms_le : ∀ l : Fin m, (tau.background l : ℝ) * (V.valuation (.background sign band l) x).re ≤
                (tau.background l : ℝ) * M := by
              intro l
              have h_eq : V.valuation (.background sign band l) x =
                  (C.background sign band l).value (S.room.background l) x := hbgEq l hx
              rw [h_eq]
              exact mul_le_mul_of_nonneg_left (hbg l) (Nat.cast_nonneg _)
            exact (Finset.sum_le_sum fun l _ => h_terms_le l).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
          have h_bg_nonneg : 0 ≤ ∑ l : Fin m, (tau.background l : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have h_exp_le := logPlusNorm_exp_le (mul_nonneg h_bg_nonneg hM) h_bg_re
          have h_bg_sum_le : (∑ l : Fin m, (tau.background l : ℝ)) ≤ termBgSumBound terms :=
            le_foldr_max_zero (List.mem_map.mpr ⟨tau, htau, rfl⟩)
          have h_val_le : (∑ l : Fin m, (tau.background l : ℝ)) * M ≤ termK_C_exp_val terms * t := by
            have h1 : (∑ l : Fin m, (tau.background l : ℝ)) * M ≤ termBgSumBound terms * M :=
              mul_le_mul_of_nonneg_right h_bg_sum_le hM
            have h2 : termBgSumBound terms * M ≤ termBgSumBound terms * t :=
              mul_le_mul_of_nonneg_left hMt (h_bg_nonneg.trans h_bg_sum_le)
            have h3 : termBgSumBound terms * t ≤ termK_C_exp_val terms * t :=
              mul_le_mul_of_nonneg_right (le_max_right 1 _) ht0
            linarith
          exact h_exp_le.trans h_val_le
        have hexp := h_exp (PacketFormula.sum (List.ofFn fun l : Fin m =>
          PacketFormula.mul (.constant (tau.background l : ℂ)) (.atom (.background sign band l))))
          V.valuation S.domain S.domain_open h_sm_bg_inner x hx word hw
          (termK_C_sum K_m K_bin terms * t) (termK_C_exp_val terms * t)
          (mul_nonneg (termK_C_sum_nonneg K_m K_bin hK_m hK_bin terms) ht0)
          (mul_nonneg (termK_C_exp_val_nonneg terms) ht0)
          h_sum_mono h_exp_val
        have hC_absorb := control_exp_absorb (le_trans zero_le_one hK_exp) ht1
          (A := termK_C_sum K_m K_bin terms) (B := termK_C_exp_val terms)
        exact sourceFormulaControl_mono hC_absorb hexp
      have h_ctrl_ABC : sourceFormulaControl (sourceTaylorABC C sign band tau)
          V.valuation x word (termK_ABC K_bin K_exp K_m K_fac terms * t) := by
        have hAB_in : termK_AB K_bin K_fac terms * t ≤ termK_ABC_in K_bin K_exp K_m K_fac terms * t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
        have hC_in : termK_C K_exp K_m K_bin terms * t ≤ termK_ABC_in K_bin K_exp K_m K_fac terms * t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
        have hbin := (h_bin (sourceTaylorAB C sign band tau) (sourceTaylorC C sign band tau)
          V.valuation S.domain S.domain_open
          h_sm_AB h_sm_bg x hx word hw (termK_ABC_in K_bin K_exp K_m K_fac terms * t)
          (mul_nonneg (termK_ABC_in_nonneg K_bin K_exp K_m K_fac hK_bin terms) ht0) (sourceFormulaControl_mono hAB_in h_ctrl_AB)
          (sourceFormulaControl_mono hC_in h_ctrl_C)).2
        have hABC_absorb := control_step_absorb (le_trans zero_le_one hK_bin) ht1
          (A := termK_ABC_in K_bin K_exp K_m K_fac terms)
        exact sourceFormulaControl_mono hABC_absorb hbin
      have h_ctrl_D : sourceFormulaControl
          (sourceBandMonomialFormula C sign band tau.rate) V.valuation x word
          (termK_D K_exp K_m K_bin K_tri terms * t) := by
        unfold sourceBandMonomialFormula
        have h_prod_ctrl : ∀ l ∈ (List.finRange m).filter fun l => decide (band ≤ l),
            sourceFormulaControl (.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l))
              V.valuation x word (termK_D_prod K_bin K_tri terms * t) := by
          intro l hl
          rw [List.mem_filter] at hl
          have hl_band : band ≤ l := of_decide_eq_true hl.2
          have h_sm_c : ContDiffOn ℝ (⊤ : ℕ∞) ((PacketFormula.constant (-(tau.rate l : ℂ))).eval V.valuation) S.domain := by
            simp only [PacketFormula.eval]; exact contDiffOn_const
          have h_sm_s : ContDiffOn ℝ (⊤ : ℕ∞) ((sourceScaleFormula C sign band l).eval V.valuation) S.domain :=
            h_scale_smooth l
          have h_const := sourceFormulaControl_constant (-(tau.rate l : ℂ)) V.valuation x word
          have h_rate_atom_le : logPlusNorm (-(tau.rate l : ℂ)) ≤ termRateAtomBound terms := by
            have hmem : logPlusNorm (-(tau.rate l : ℂ)) ∈ (terms.flatMap fun τ => (List.finRange m).map fun i => logPlusNorm (-(τ.rate i : ℂ))) := by
              rw [List.mem_flatMap]
              exact ⟨tau, htau, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
            exact le_foldr_max_zero hmem
          have h_ctrl_c : sourceFormulaControl (.constant (-(tau.rate l : ℂ))) V.valuation x word (termK_D_in K_tri terms * t) := by
            have h1 : termRateAtomBound terms ≤ termRateAtomBound terms + 1 := by linarith
            have h2 : termRateAtomBound terms + 1 ≤ termK_D_in K_tri terms := le_max_right K_tri _
            have h3 : termK_D_in K_tri terms ≤ termK_D_in K_tri terms * t :=
              le_mul_self_of_ge_one (hK_tri.trans (le_max_left K_tri _)) ht1
            exact sourceFormulaControl_mono (h_rate_atom_le.trans (h1.trans (h2.trans h3))) h_const
          have h_scale_in : K_tri * t ≤ termK_D_in K_tri terms * t :=
            mul_le_mul_of_nonneg_right (le_max_left K_tri _) ht0
          have h_ctrl_s : sourceFormulaControl (sourceScaleFormula C sign band l) V.valuation x word (termK_D_in K_tri terms * t) :=
            sourceFormulaControl_mono h_scale_in (h_scale_ctrl l hl_band)
          have hbin := (h_bin (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l)
            V.valuation S.domain S.domain_open h_sm_c h_sm_s x hx word hw (termK_D_in K_tri terms * t)
            (mul_nonneg (termK_D_in_nonneg K_tri hK_tri terms) ht0) h_ctrl_c h_ctrl_s).2
          have hD_prod_absorb := control_step_absorb (le_trans zero_le_one hK_bin) ht1 (A := termK_D_in K_tri terms)
          exact sourceFormulaControl_mono hD_prod_absorb hbin
        have h_len : (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l)).length ≤ m := by
          simp only [List.length_map]
          exact le_trans (List.length_filter_le _ _) (by simp)
        have h_sum_ctrl := (h_m (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l))
          h_len V.valuation S.domain S.domain_open
          (by
            intro f hf
            rw [List.mem_map] at hf
            obtain ⟨l, _, rfl⟩ := hf
            simp only [PacketFormula.eval]
            exact contDiffOn_const.mul (h_scale_smooth l))
          x hx word hw (termK_D_prod K_bin K_tri terms * t) (mul_nonneg (termK_D_prod_nonneg K_bin K_tri hK_bin hK_tri terms) ht0) (by
            intro f hf
            rw [List.mem_map] at hf
            obtain ⟨l, hl, rfl⟩ := hf
            exact h_prod_ctrl l hl)).1
        have h_sum_mono : sourceFormulaControl
            (PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
              fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l)))
            V.valuation x word (termK_D_sum K_m K_bin K_tri terms * t) := by
          have hD_sum_absorb := control_step_absorb (le_trans zero_le_one hK_m) ht1 (A := termK_D_prod K_bin K_tri terms)
          exact sourceFormulaControl_mono hD_sum_absorb h_sum_ctrl
        have h_scale_eval : ∀ l : Fin m, band ≤ l → (sourceScaleFormula C sign band l).eval V.valuation x =
            S.room.scaleValue l x := by
          intro l hl
          have h_app := triangularSourceScaleFormula_value S.room V.valuation x
            ((S.mem_domain x).mp hx).1 (fun q => hbgEq q hx) m l (Nat.sub_le m l.val)
          exact h_app
        have h_abs_le : |((PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l))).eval V.valuation x).re| ≤
            (∑ l : Fin m, |tau.rate l|) * Y := by
          refine formula_sum_filter_rate_re_abs_le sign band tau.rate V.valuation x
            (fun l => S.room.scaleValue l x) h_scale_eval Y hY (fun l hl => ?_)
          have := hscale l hl
          have h_log_nn : 0 ≤ logPlusNorm (S.room.scaleValue l x) := by
            unfold logPlusNorm
            exact Real.log_nonneg (le_max_left 1 _)
          linarith
        have h_exp_le := logPlusNorm_exp_abs_le h_abs_le
        have h_rate_sum_le : (∑ l : Fin m, |tau.rate l|) ≤ termRateSumBound terms :=
          le_foldr_max_zero (List.mem_map.mpr ⟨tau, htau, rfl⟩)
        have h_val_le : (∑ l : Fin m, |tau.rate l|) * Y ≤ termK_D_exp_val terms * t := by
          have h_rate_nonneg : 0 ≤ ∑ l : Fin m, |tau.rate l| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h1 : (∑ l : Fin m, |tau.rate l|) * Y ≤ termRateSumBound terms * Y :=
            mul_le_mul_of_nonneg_right h_rate_sum_le hY
          have h2 : termRateSumBound terms * Y ≤ termRateSumBound terms * t :=
            mul_le_mul_of_nonneg_left hYt (h_rate_nonneg.trans h_rate_sum_le)
          have h3 : termRateSumBound terms * t ≤ termK_D_exp_val terms * t :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) ht0
          linarith
        have h_exp_val := h_exp_le.trans h_val_le
        have hexp := h_exp (PacketFormula.sum (((List.finRange m).filter fun l => decide (band ≤ l)).map
            fun l => PacketFormula.mul (.constant (-(tau.rate l : ℂ))) (sourceScaleFormula C sign band l)))
          V.valuation S.domain S.domain_open h_sm_rate_inner x hx word hw
          (termK_D_sum K_m K_bin K_tri terms * t) (termK_D_exp_val terms * t)
          (mul_nonneg (termK_D_sum_nonneg K_m K_bin K_tri hK_m hK_bin hK_tri terms) ht0)
          (mul_nonneg (termK_D_exp_val_nonneg terms) ht0)
          h_sum_mono h_exp_val
        have hD_absorb := control_exp_absorb (le_trans zero_le_one hK_exp) ht1
          (A := termK_D_sum K_m K_bin K_tri terms) (B := termK_D_exp_val terms)
        exact sourceFormulaControl_mono hD_absorb hexp
      have hABC_in : termK_ABC K_bin K_exp K_m K_fac terms * t ≤ termK_term_in K_bin K_exp K_m K_fac K_tri terms * t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
      have hD_in : termK_D K_exp K_m K_bin K_tri terms * t ≤ termK_term_in K_bin K_exp K_m K_fac K_tri terms * t :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
      have hbin := (h_bin (sourceTaylorABC C sign band tau) (sourceBandMonomialFormula C sign band tau.rate)
        V.valuation S.domain S.domain_open
        h_sm_ABC h_sm_rate x hx word hw (termK_term_in K_bin K_exp K_m K_fac K_tri terms * t)
        (mul_nonneg (termK_term_in_nonneg K_bin K_exp K_m K_fac K_tri hK_bin terms) ht0) (sourceFormulaControl_mono hABC_in h_ctrl_ABC)
        (sourceFormulaControl_mono hD_in h_ctrl_D)).2
      have hterm_absorb := control_step_absorb (le_trans zero_le_one hK_bin) ht1
        (A := termK_term_in K_bin K_exp K_m K_fac K_tri terms)
      exact sourceFormulaControl_mono hterm_absorb hbin
    have h_terms_sum := (h_sum (terms.map (sourceTaylorTermFormula C sign band))
      (by simp) V.valuation S.domain S.domain_open
      (by
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨tau, htau, rfl⟩ := hf
        exact h_term_smooth tau htau)
      x hx word hw (termK_term K_bin K_exp K_m K_fac K_tri terms * t) (mul_nonneg (termK_term_nonneg K_bin K_exp K_m K_fac K_tri hK_bin terms) ht0)
      (by
        intro f hf
        rw [List.mem_map] at hf
        obtain ⟨tau, htau, rfl⟩ := hf
        exact h_term_ctrl tau htau)).1
    have hfinal_absorb := control_step_absorb (le_trans zero_le_one hK_sum) ht1
      (A := termK_term K_bin K_exp K_m K_fac K_tri terms)
    have h_max_le : (K_sum * (termK_term K_bin K_exp K_m K_fac K_tri terms + 1)) * t ≤
        seriesK_final K_sum K_bin K_exp K_m K_fac K_tri terms * t :=
      mul_le_mul_of_nonneg_right (le_max_right 1 _) ht0
    exact sourceFormulaControl_mono (le_trans hfinal_absorb h_max_le) h_terms_sum


end Hilbert16.ExponentialMonomial
