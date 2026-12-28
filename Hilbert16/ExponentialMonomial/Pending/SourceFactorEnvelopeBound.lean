import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.ExpJetFormShape
import Hilbert16.ExponentialMonomial.Pending.ExponentialSourceFormSpec
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceValues
import Hilbert16.ExponentialMonomial.SourceFactorEnvelope
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Finite source coefficients from actual factor envelopes -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A subword of a bounded word still has every independent subjet bounded. -/
private theorem formulaSubJetLogBound_sublist {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (f : PacketFormula C) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) {word u : List (ComplexDerivativeSlot (n + k))}
    (hu : u.Sublist word) (G : ℝ) (h : formulaSubJetLogBound f v x word G) :
    formulaSubJetLogBound f v x u G :=
  fun t ht => h t (ht.trans hu)

/-- The source envelope restricts along a sublist. The exponential value
does not depend on the derivative word. -/
private theorem formulaSourceEnvelope_sublist {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    {word u : List (ComplexDerivativeSlot (n + k))} (hu : u.Sublist word) (G : ℝ)
    (f : PacketFormula C) (h : formulaSourceEnvelope v x word G f) :
    formulaSourceEnvelope v x u G f := by
  induction f with
  | constant _ => trivial
  | coordinate _ => trivial
  | atom _ => trivial
  | inv _ => trivial
  | differentiate _ _ => trivial
  | add f g ihf ihg =>
    exact ⟨ihf h.1, ihg h.2⟩
  | mul f g ihf ihg =>
    exact ⟨ihf h.1, ihg h.2.1,
      formulaSubJetLogBound_sublist f v x hu G h.2.2.1,
      formulaSubJetLogBound_sublist g v x hu G h.2.2.2⟩
  | exp f ih =>
    exact ⟨ih h.1, formulaSubJetLogBound_sublist f v x hu G h.2.1, h.2.2⟩

/-- The symbolic derivative word evaluates to the nested independent jet. -/
private theorem formulaJetWord_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (formulaJetWord f word).eval v = complexIndependentJet word (f.eval v) := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | mk j imaginary =>
      simp only [formulaJetWord, List.foldr_cons, PacketFormula.eval]
      rw [show List.foldr (fun slot g => PacketFormula.differentiate slot g) f rest =
          formulaJetWord f rest by rfl, ih]
      rfl

private theorem formulaJetWord_eval_apply {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    (formulaJetWord f word).eval v x = complexIndependentJet word (f.eval v) x :=
  congrFun (formulaJetWord_eval f v word) x

/-- The folded product of symbolic jets evaluates to the product of the jets. -/
private theorem eval_factorWords {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (ws : List (List (ComplexDerivativeSlot (n + k)))) (x : ComplexSpace (n + k)) :
    ((ws.map fun u => formulaJetWord f u).foldr PacketFormula.mul (.constant 1)).eval v x =
      (ws.map fun u => complexIndependentJet u (f.eval v) x).prod := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, PacketFormula.eval]
    rw [formulaJetWord_eval, ih]

/-- `logPlusNorm` of a finite product is at most the sum of the factors. -/
private theorem logPlusNorm_list_prod_le (zs : List ℂ) (G : ℝ)
    (h : ∀ z ∈ zs, logPlusNorm z ≤ G) :
    logPlusNorm zs.prod ≤ (zs.length : ℝ) * G := by
  induction zs with
  | nil =>
    have h1 : logPlusNorm (1 : ℂ) = 0 := by
      unfold logPlusNorm
      simp [norm_one, max_self, Real.log_one]
    simpa [List.prod_nil, List.length_nil] using h1.le
  | cons z zs ih =>
    simp only [List.prod_cons, List.length_cons, Nat.cast_succ]
    calc
      logPlusNorm (z * zs.prod) ≤ logPlusNorm z + logPlusNorm zs.prod :=
        logPlusNorm_mul_le _ _
      _ ≤ G + (zs.length : ℝ) * G :=
        add_le_add (h z (List.mem_cons_self))
          (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))
      _ = ((zs.length : ℝ) + 1) * G := by ring

/-- A source factor and one jet of logarithmic size `G` cost one extra unit. -/
private theorem logPlusNorm_source_jet_le {a b : ℂ} {K G : ℝ} (_hG : 0 ≤ G)
    (ha : logPlusNorm a ≤ K * (G + 1)) (hb : logPlusNorm b ≤ G) :
    logPlusNorm (a * b) ≤ (K + 1) * (G + 1) := by
  have hsum : logPlusNorm (a * b) ≤ K * (G + 1) + G :=
    (logPlusNorm_mul_le a b).trans (add_le_add ha hb)
  have hstep : K * (G + 1) + G ≤ (K + 1) * (G + 1) := by
    have hG1 : G ≤ G + 1 := le_add_of_nonneg_right zero_le_one
    have hr : K * (G + 1) + (G + 1) = (K + 1) * (G + 1) := by ring
    exact le_trans (add_le_add_right hG1 _) (le_of_eq hr)
  exact le_trans hsum hstep

private theorem logPlusNorm_jet_source_le {a b : ℂ} {K G : ℝ} (hG : 0 ≤ G)
    (ha : logPlusNorm a ≤ K * (G + 1)) (hb : logPlusNorm b ≤ G) :
    logPlusNorm (b * a) ≤ (K + 1) * (G + 1) := by
  rw [mul_comm b a]
  exact logPlusNorm_source_jet_le hG ha hb

private theorem le_max_succ_left {Kf Kg G A : ℝ} (hG : 0 ≤ G)
    (h : A ≤ (Kf + 1) * (G + 1)) :
    A ≤ (max Kf Kg + 1) * (G + 1) := by
  exact le_trans h (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_max_left Kf Kg) 1) (add_nonneg hG zero_le_one))

private theorem le_max_succ_right {Kf Kg G A : ℝ} (hG : 0 ≤ G)
    (h : A ≤ (Kg + 1) * (G + 1)) :
    A ≤ (max Kf Kg + 1) * (G + 1) := by
  exact le_trans h (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_max_right Kf Kg) 1) (add_nonneg hG zero_le_one))

/-- One exponential layer: unit coefficient, at most `N` jets, and the
actual exponential value. -/
private theorem logPlusNorm_exp_layer {fac inner : ℂ} {Kf G : ℝ} {N : ℕ}
    (_hG : 0 ≤ G) (hfac : logPlusNorm fac ≤ (N : ℝ) * G + G)
    (hinner : logPlusNorm inner ≤ Kf * (G + 1)) :
    logPlusNorm (fac * inner) ≤ (Kf + (N : ℝ) + 1) * (G + 1) := by
  have hsum : logPlusNorm (fac * inner) ≤ (N : ℝ) * G + G + Kf * (G + 1) :=
    (logPlusNorm_mul_le fac inner).trans (add_le_add hfac hinner)
  have hcoef : 0 ≤ (N : ℝ) + 1 := add_nonneg (Nat.cast_nonneg N) zero_le_one
  have hrew : (N : ℝ) * G + G = ((N : ℝ) + 1) * G := by ring
  have hgrow : ((N : ℝ) + 1) * G ≤ ((N : ℝ) + 1) * (G + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hcoef
  have hleft : (N : ℝ) * G + G ≤ ((N : ℝ) + 1) * (G + 1) :=
    le_trans (le_of_eq hrew) hgrow
  have htot : (N : ℝ) * G + G + Kf * (G + 1) ≤
      ((N : ℝ) + 1) * (G + 1) + Kf * (G + 1) := add_le_add_left hleft _
  have hr : ((N : ℝ) + 1) * (G + 1) + Kf * (G + 1) =
      (Kf + (N : ℝ) + 1) * (G + 1) := by ring
  exact le_trans hsum (le_trans htot (le_of_eq hr))

/-- Indexed Faà data has coefficient one, and every selected word is a
sublist of length at most the original word. -/
private theorem exponentialSourceForm_coeff_words {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ exponentialSourceForm word,
      p.coefficient = 1 ∧ p.sourceWord.Sublist word ∧
        p.factorWords.length ≤ word.length ∧
        ∀ u ∈ p.factorWords, u.Sublist word := by
  intro p hp
  simp only [exponentialSourceForm, List.mem_flatMap, List.mem_cons, List.mem_map] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  have hshape := expJetForm_shape word q hq
  rcases hpq with rfl | ⟨i, _, rfl⟩
  · exact ⟨hshape.1, List.nil_sublist word, hshape.2,
      fun u hu => expJetForm_mem_sublist word q hq u hu⟩
  · exact ⟨hshape.1,
      expJetForm_mem_sublist word q hq _ (List.get_mem q.2 i),
      le_trans (List.eraseIdx_sublist q.2 i.val).length_le hshape.2,
      fun u hu => expJetForm_mem_sublist word q hq u (List.mem_of_mem_eraseIdx hu)⟩

/-- Induct on the formula uniformly over words of length at most N. Restrict
the envelope to source subwords using transitivity of Sublist. Products use
logPlusNorm_mul_le; exponentials use formulaSourceValues and the original
Faà form's unit coefficients and bounded number of subword factors. Choose
one constant for each syntactic case, independent of valuation and point.
No growth of an exponential is inferred from the log size of its exponent.
Source: 04-calculus.tex:356–367,407–452. -/
theorem sourceFactor_logBound_of_envelope {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (f : PacketFormula C) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (word : List (ComplexDerivativeSlot (n + k))), word.length ≤ N →
      ∀ (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
        (G : ℝ), 0 ≤ G → formulaSourceEnvelope v x word G f →
      ∀ q ∈ formulaSourceExpansion f word,
        logPlusNorm (q.factor.eval v x) ≤ K * (G + 1) := by
  induction f with
  | constant _ =>
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ q hq => by
      simp only [formulaSourceExpansion] at hq
      cases hq⟩
  | coordinate _ =>
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ q hq => by
      simp only [formulaSourceExpansion] at hq
      cases hq⟩
  | atom _ =>
    exact ⟨0, le_rfl, fun _ _ v x _ _ _ q hq => by
      simp only [formulaSourceExpansion, List.mem_singleton] at hq
      subst hq
      simp [PacketFormula.eval, logPlusNorm, norm_one, max_self, Real.log_one, zero_mul]⟩
  | inv _ =>
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ q hq => by
      simp only [formulaSourceExpansion] at hq
      cases hq⟩
  | differentiate _ _ =>
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ q hq => by
      simp only [formulaSourceExpansion] at hq
      cases hq⟩
  | add f g ihf ihg =>
    obtain ⟨Kf, hKf, hf⟩ := ihf
    obtain ⟨Kg, _hKg, hg⟩ := ihg
    refine ⟨max Kf Kg, le_trans hKf (le_max_left _ _), ?_⟩
    intro word hw v x G hG henv q hq
    obtain ⟨hfenv, hgenv⟩ := henv
    simp only [formulaSourceExpansion, List.mem_append] at hq
    rcases hq with hq | hq
    · exact le_trans (hf word hw v x G hG hfenv q hq)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hG zero_le_one))
    · exact le_trans (hg word hw v x G hG hgenv q hq)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hG zero_le_one))
  | mul f g ihf ihg =>
    obtain ⟨Kf, hKf, hf⟩ := ihf
    obtain ⟨Kg, _hKg, hg⟩ := ihg
    refine ⟨max Kf Kg + 1, add_nonneg (le_trans hKf (le_max_left _ _)) zero_le_one, ?_⟩
    intro word hw v x G hG henv q hq
    obtain ⟨hfenv, hgenv, hsf, hsg⟩ := henv
    simp only [formulaSourceExpansion, List.mem_flatMap] at hq
    obtain ⟨uv, huv, hq⟩ := hq
    have hsplit := wordSplits_sublist word uv huv
    simp only [List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q0, hq0, hqeq⟩ | ⟨q0, hq0, hqeq⟩
    · have hrec := hf uv.1 (le_trans hsplit.1.length_le hw) v x G hG
        (formulaSourceEnvelope_sublist v x hsplit.1 G f hfenv) q0 hq0
      have hjet : logPlusNorm ((formulaJetWord g uv.2).eval v x) ≤ G := by
        rw [formulaJetWord_eval_apply g v uv.2 x]
        exact hsg uv.2 hsplit.2
      have hfac : q.factor.eval v x =
          q0.factor.eval v x * (formulaJetWord g uv.2).eval v x := by
        cases hqeq
        simp [PacketFormula.eval]
      rw [hfac]
      exact le_max_succ_left hG (logPlusNorm_source_jet_le hG hrec hjet)
    · have hrec := hg uv.2 (le_trans hsplit.2.length_le hw) v x G hG
        (formulaSourceEnvelope_sublist v x hsplit.2 G g hgenv) q0 hq0
      have hjet : logPlusNorm ((formulaJetWord f uv.1).eval v x) ≤ G := by
        rw [formulaJetWord_eval_apply f v uv.1 x]
        exact hsf uv.1 hsplit.1
      have hfac : q.factor.eval v x =
          (formulaJetWord f uv.1).eval v x * q0.factor.eval v x := by
        cases hqeq
        simp [PacketFormula.eval]
      rw [hfac]
      exact le_max_succ_right hG (logPlusNorm_jet_source_le hG hrec hjet)
  | exp f ih =>
    obtain ⟨Kf, hKf, hf⟩ := ih
    refine ⟨Kf + (N : ℝ) + 1,
      add_nonneg (add_nonneg hKf (Nat.cast_nonneg _)) zero_le_one, ?_⟩
    intro word hw v x G hG henv q hq
    obtain ⟨hfenv, hsf, hexp⟩ := henv
    simp only [formulaSourceExpansion, List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    simp only [List.mem_map] at hq
    obtain ⟨q0, hq0, hqeq⟩ := hq
    have hspec := exponentialSourceForm_coeff_words word p hp
    have hprod : logPlusNorm ((p.factorWords.map fun u =>
        complexIndependentJet u (f.eval v) x).prod) ≤ (N : ℝ) * G := by
      have hlist := logPlusNorm_list_prod_le
        (p.factorWords.map fun u => complexIndependentJet u (f.eval v) x) G
        (fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          exact hsf u (hspec.2.2.2 u hu))
      have hlist' : logPlusNorm ((p.factorWords.map fun u =>
          complexIndependentJet u (f.eval v) x).prod) ≤
          (p.factorWords.length : ℝ) * G := by
        simpa [List.length_map] using hlist
      exact le_trans hlist' (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_trans hspec.2.2.1 hw)) hG)
    have hfac : logPlusNorm ((exponentialSourceFactorFormula p f).eval v x) ≤
        (N : ℝ) * G + G := by
      have hval : (exponentialSourceFactorFormula p f).eval v x =
          (p.factorWords.map fun u => complexIndependentJet u (f.eval v) x).prod *
            Complex.exp (f.eval v x) := by
        have hbase : (exponentialSourceFactorFormula p f).eval v x =
            p.coefficient *
              (p.factorWords.map fun u => complexIndependentJet u (f.eval v) x).prod *
                Complex.exp (f.eval v x) := by
          simp only [exponentialSourceFactorFormula, PacketFormula.eval]
          rw [eval_factorWords]
        rw [hspec.1] at hbase
        simpa [one_mul] using hbase
      rw [hval]
      exact (logPlusNorm_mul_le _ _).trans (add_le_add hprod hexp)
    have hinner := hf p.sourceWord (le_trans hspec.2.1.length_le hw) v x G hG
      (formulaSourceEnvelope_sublist v x hspec.2.1 G f hfenv) q0 hq0
    have hprodEval : q.factor.eval v x =
        (exponentialSourceFactorFormula p f).eval v x * q0.factor.eval v x := by
      cases hqeq
      simp [PacketFormula.eval]
    rw [hprodEval]
    exact logPlusNorm_exp_layer hG hfac hinner

end Hilbert16.ExponentialMonomial
