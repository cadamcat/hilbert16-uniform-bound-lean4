import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwning
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeriesIndex
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Derivatives of the transition split

The coefficient of a colored product of letter series is a finite sum of products of letter
functions; its derivatives are bounded by the letters' bounds, and the change of the product when
every letter changes by a small amount is small. The split of a transition into recentering
changes and letter changes, and the weighted coefficients beyond the retained exponents, are
bounded accordingly in every requested derivative.
Source: `04-calculus.tex:280–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {d s : ℕ} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {V : Set (ComplexSpace d)}

/-! ## Colored coefficients -/

/-- The colored letter sequences of length `k` in the letter sets with total `μ`. -/
def sequences {k : ℕ} (L : Fin s → Finset Γ) (c₁ : Fin k → Fin s) (μ : Γ) :
    Finset (Fin k → Γ) :=
  (Fintype.piFinset fun q => L (c₁ q)).filter fun ν => ∑ q, ν q = μ

/-- The coefficient at `μ` of a colored product of letter series, as a function. -/
def seqCoeff {k : ℕ} (L : Fin s → Finset Γ) (v : Fin s → Γ → ComplexSpace d → ℂ)
    (c₁ : Fin k → Fin s) (μ : Γ) (x : ComplexSpace d) : ℂ :=
  ∑ ν ∈ sequences L c₁ μ, ∏ q, v (c₁ q) (ν q) x

theorem prod_letterSeries_coeff_eq_seqCoeff {k : ℕ} (L : Fin s → Finset Γ)
    (v : Fin s → Γ → ComplexSpace d → ℂ) (c₁ : Fin k → Fin s) (μ : Γ) (x : ComplexSpace d) :
    (∏ q, letterSeries (L (c₁ q)) (fun ν => v (c₁ q) ν x)).coeff μ = seqCoeff L v c₁ μ x := by
  rw [seqCoeff, sequences, Finset.sum_filter]
  exact prod_letterSeries_coeff _ _ μ

theorem mem_sequences {k : ℕ} {L : Fin s → Finset Γ} {c₁ : Fin k → Fin s} {μ : Γ}
    {ν : Fin k → Γ} (hν : ν ∈ sequences L c₁ μ) :
    (∀ q, ν q ∈ L (c₁ q)) ∧ ∑ q, ν q = μ := by
  obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hν
  exact ⟨Fintype.mem_piFinset.mp hpi, hsum⟩

theorem seqCoeff_smooth {k : ℕ} (L : Fin s → Finset Γ) {v : Fin s → Γ → ComplexSpace d → ℂ}
    (hv : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (v i ν) V) (c₁ : Fin k → Fin s) (μ : Γ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (seqCoeff L v c₁ μ) V := by
  show ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ ν ∈ sequences L c₁ μ, ∏ q, v (c₁ q) (ν q) x) V
  apply ContDiffOn.sum
  intro ν hν
  apply contDiffOn_prod
  intro q _
  exact hv _ _ ((mem_sequences hν).1 q)

theorem card_sequences_le {k : ℕ} (L : Fin s → Finset Γ) (c₁ : Fin k → Fin s) (μ : Γ) :
    ((sequences L c₁ μ).card : ℝ) ≤ (∑ i, ((L i).card : ℝ)) ^ k := by
  have h1 : (sequences L c₁ μ).card ≤ (Fintype.piFinset fun q => L (c₁ q)).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset] at h1
  have h2 : ∀ q, ((L (c₁ q)).card : ℝ) ≤ ∑ i, ((L i).card : ℝ) := fun q =>
    Finset.single_le_sum (f := fun i => ((L i).card : ℝ)) (fun i _ => by positivity)
      (Finset.mem_univ _)
  calc ((sequences L c₁ μ).card : ℝ) ≤ ∏ q, ((L (c₁ q)).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∏ _q : Fin k, ∑ i, ((L i).card : ℝ) :=
        Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q _ => h2 q)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Derivatives of a colored coefficient. -/
theorem seqCoeff_jet_le (hV : IsOpen V) {x : ComplexSpace d} (hx : x ∈ V) {k r : ℕ}
    (L : Fin s → Finset Γ) {v : Fin s → Γ → ComplexSpace d → ℂ}
    (hv : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (v i ν) V) (c₁ : Fin k → Fin s) (μ : Γ)
    {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (v i ν) x‖ ≤ M)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (seqCoeff L v c₁ μ) x‖ ≤
      (∑ i, ((L i).card : ℝ)) ^ k * ((2 : ℝ) ^ r * M) ^ k := by
  have h2M : 0 ≤ (2 : ℝ) ^ r * M := mul_nonneg (by positivity) (by linarith)
  have hsm : ∀ ν ∈ sequences L c₁ μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ q, v (c₁ q) (ν q) x) V := fun ν hν =>
    contDiffOn_prod fun q _ => hv _ _ ((mem_sequences hν).1 q)
  rw [show seqCoeff L v c₁ μ = fun x => ∑ ν ∈ sequences L c₁ μ, ∏ q, v (c₁ q) (ν q) x from rfl,
    jet_sum hV _ _ hsm w hx]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ν ∈ sequences L c₁ μ,
      ‖complexIndependentJet w (fun x => ∏ q, v (c₁ q) (ν q) x) x‖ ≤ ((2 : ℝ) ^ r * M) ^ k := by
    intro ν hν
    have h := norm_independentJet_finprod_uniform (Finset.univ : Finset (Fin k))
      (fun q => v (c₁ q) (ν q)) hV (fun q _ => hv _ _ ((mem_sequences hν).1 q)) hM hx
      (fun q _ => hb _ _ ((mem_sequences hν).1 q)) w hw
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  calc ∑ ν ∈ sequences L c₁ μ, ‖complexIndependentJet w (fun x => ∏ q, v (c₁ q) (ν q) x) x‖
      ≤ ∑ _ν ∈ sequences L c₁ μ, ((2 : ℝ) ^ r * M) ^ k := Finset.sum_le_sum hterm
    _ = ((sequences L c₁ μ).card : ℝ) * ((2 : ℝ) ^ r * M) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_sequences_le L c₁ μ) (pow_nonneg h2M k)

/-- Derivatives of the change of a colored coefficient. -/
theorem seqCoeff_sub_jet_le (hV : IsOpen V) {x : ComplexSpace d} (hx : x ∈ V) {k r : ℕ}
    (L : Fin s → Finset Γ) {b t : Fin s → Γ → ComplexSpace d → ℂ}
    (hbs : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (b i ν) V)
    (hts : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (t i ν) V) (c₁ : Fin k → Fin s) (μ : Γ)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hb : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (b i ν) x‖ ≤ M)
    (ht : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (t i ν) x‖ ≤ M)
    (hd : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => b i ν x - t i ν x) x‖ ≤ ε)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (fun x => seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x) x‖ ≤
      (∑ i, ((L i).card : ℝ)) ^ k * ((k : ℝ) * ((2 : ℝ) ^ r * M) ^ k * ε) := by
  have h2M : 0 ≤ (2 : ℝ) ^ r * M := mul_nonneg (by positivity) (by linarith)
  have hfun : (fun x => seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x) = fun x =>
      ∑ ν ∈ sequences L c₁ μ, ((∏ q, b (c₁ q) (ν q) x) - ∏ q, t (c₁ q) (ν q) x) := by
    funext x
    simp only [seqCoeff, Finset.sum_sub_distrib]
  have hsm : ∀ ν ∈ sequences L c₁ μ, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (∏ q, b (c₁ q) (ν q) x) - ∏ q, t (c₁ q) (ν q) x) V := fun ν hν =>
    (contDiffOn_prod fun q _ => hbs _ _ ((mem_sequences hν).1 q)).sub
      (contDiffOn_prod fun q _ => hts _ _ ((mem_sequences hν).1 q))
  rw [hfun, jet_sum hV _ _ hsm w hx]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ν ∈ sequences L c₁ μ,
      ‖complexIndependentJet w (fun x => (∏ q, b (c₁ q) (ν q) x) - ∏ q, t (c₁ q) (ν q) x) x‖ ≤
        (k : ℝ) * ((2 : ℝ) ^ r * M) ^ k * ε := by
    intro ν hν
    have h := norm_independentJet_finprod_sub_uniform (Finset.univ : Finset (Fin k))
      (fun q => b (c₁ q) (ν q)) (fun q => t (c₁ q) (ν q)) hV
      (fun q _ => hbs _ _ ((mem_sequences hν).1 q)) (fun q _ => hts _ _ ((mem_sequences hν).1 q))
      hM hε hx (fun q _ => hb _ _ ((mem_sequences hν).1 q))
      (fun q _ => ht _ _ ((mem_sequences hν).1 q)) (fun q _ => hd _ _ ((mem_sequences hν).1 q))
      w hw
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  calc ∑ ν ∈ sequences L c₁ μ, ‖complexIndependentJet w
        (fun x => (∏ q, b (c₁ q) (ν q) x) - ∏ q, t (c₁ q) (ν q) x) x‖
      ≤ ∑ _ν ∈ sequences L c₁ μ, (k : ℝ) * ((2 : ℝ) ^ r * M) ^ k * ε :=
        Finset.sum_le_sum hterm
    _ = ((sequences L c₁ μ).card : ℝ) * ((k : ℝ) * ((2 : ℝ) ^ r * M) ^ k * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_sequences_le L c₁ μ)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h2M k)) hε)

/-! ## The split -/

/-- The split of a transition: recentering changes times parent coefficients, and recentered
Taylor polynomials times changes of coefficients. -/
def splitSum (N : ℕ) (L : Fin s → Finset Γ) (b t : Fin s → Γ → ComplexSpace d → ℂ) (μ : Γ)
    (gap poly : (k : ℕ) → (Fin k → Fin s) → ComplexSpace d → ℂ) (x : ComplexSpace d) : ℂ :=
  ∑ k ∈ range N, (1 / (k.factorial : ℂ)) * ∑ c₁ : Fin k → Fin s,
    (gap k c₁ x * seqCoeff L b c₁ μ x +
      poly k c₁ x * (seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x))

/-- The constant of the split estimate. -/
def splitConstant (s r K₀ : ℕ) (ℓ M : ℝ) : ℝ :=
  ∑ k ∈ range (K₀ + 1), (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k))

theorem splitConstant_nonneg (s r K₀ : ℕ) {ℓ M : ℝ} (hℓ : 0 ≤ ℓ) (hM : 0 ≤ M) :
    0 ≤ splitConstant s r K₀ ℓ M := by
  unfold splitConstant
  have h2M : 0 ≤ (2 : ℝ) ^ r * M := mul_nonneg (by positivity) hM
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hℓ k) (pow_nonneg h2M k)))
      (by positivity))

theorem jet_const_mul (hV : IsOpen V) (c : ℂ) {g : ComplexSpace d → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ V) :
    complexIndependentJet w (fun y => c * g y) x = c * complexIndependentJet w g x :=
  complexIndependentJet_const_mul w c g V hV
    (smooth_jets_differentiable _ V hV (contDiffOn_const.mul hg))
    (smooth_jets_differentiable g V hV hg) x hx

/-- **Derivatives of the split.** If only colored sequences of length at most `K₀` reach the
prefix, the recentering changes are bounded by `G`, the recentered polynomials by `H`, the
letters and their next weighted sums by `M`, and their differences by `ε`, the split is bounded
by a constant times `G + H ε`.
Source: `04-calculus.tex:280–306,616–652`. -/
theorem splitSum_jet_le (hV : IsOpen V) {x : ComplexSpace d} (hx : x ∈ V) (N r K₀ : ℕ)
    (L : Fin s → Finset Γ) {b t : Fin s → Γ → ComplexSpace d → ℂ} (μ : Γ)
    {gap poly : (k : ℕ) → (Fin k → Fin s) → ComplexSpace d → ℂ}
    (hgaps : ∀ k c₁, ContDiffOn ℝ (⊤ : ℕ∞) (gap k c₁) V)
    (hpolys : ∀ k c₁, ContDiffOn ℝ (⊤ : ℕ∞) (poly k c₁) V)
    (hbs : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (b i ν) V)
    (hts : ∀ i, ∀ ν ∈ L i, ContDiffOn ℝ (⊤ : ℕ∞) (t i ν) V)
    (hK₀ : ∀ k, K₀ < k → ∀ c₁ : Fin k → Fin s, sequences L c₁ μ = ∅)
    {G H M ε : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hgap : ∀ k ≤ K₀, ∀ c₁ : Fin k → Fin s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (gap k c₁) x‖ ≤ G)
    (hpoly : ∀ k ≤ K₀, ∀ c₁ : Fin k → Fin s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (poly k c₁) x‖ ≤ H)
    (hb : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (b i ν) x‖ ≤ M)
    (ht : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (t i ν) x‖ ≤ M)
    (hd : ∀ i, ∀ ν ∈ L i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun x => b i ν x - t i ν x) x‖ ≤ ε)
    (w : List (ComplexDerivativeSlot d)) (hw : w.length ≤ r) :
    ‖complexIndependentJet w (splitSum N L b t μ gap poly) x‖ ≤
      splitConstant s r K₀ (∑ i, ((L i).card : ℝ)) M * (G + H * ε) := by
  classical
  set ℓ : ℝ := ∑ i, ((L i).card : ℝ) with hℓdef
  have hℓ : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => by positivity
  have h2M : 0 ≤ (2 : ℝ) ^ r * M := mul_nonneg (by positivity) (by linarith)
  have hGHε : 0 ≤ G + H * ε := add_nonneg hG (mul_nonneg hH hε)
  have hbase : ∀ k : ℕ, 0 ≤ (2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) := fun k =>
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hℓ k) (pow_nonneg h2M k)))
      (by positivity)
  let X (k : ℕ) (c₁ : Fin k → Fin s) : ComplexSpace d → ℂ := fun x =>
    gap k c₁ x * seqCoeff L b c₁ μ x + poly k c₁ x * (seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x)
  let term (k : ℕ) : ComplexSpace d → ℂ := fun x =>
    (1 / (k.factorial : ℂ)) * ∑ c₁ : Fin k → Fin s, X k c₁ x
  have hXs : ∀ k c₁, ContDiffOn ℝ (⊤ : ℕ∞) (X k c₁) V := fun k c₁ =>
    ((hgaps k c₁).mul (seqCoeff_smooth L hbs c₁ μ)).add
      ((hpolys k c₁).mul ((seqCoeff_smooth L hbs c₁ μ).sub (seqCoeff_smooth L hts c₁ μ)))
  have hsums : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ c₁ : Fin k → Fin s, X k c₁ x) V :=
    fun k => ContDiffOn.sum fun c₁ _ => hXs k c₁
  have hterms : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (term k) V := fun k => contDiffOn_const.mul (hsums k)
  /- Terms beyond `K₀` vanish. -/
  have hzero : ∀ k ∈ range N, term k ≠ 0 → k ≤ K₀ := by
    intro k _ hk
    by_contra hlt
    apply hk
    funext x
    have hseq : ∀ (c₁ : Fin k → Fin s) (v : Fin s → Γ → ComplexSpace d → ℂ),
        seqCoeff L v c₁ μ x = 0 := fun c₁ v => by
      rw [seqCoeff, hK₀ k (Nat.lt_of_not_le hlt) c₁, Finset.sum_empty]
    simp only [term, X, hseq, mul_zero, sub_self, add_zero, Finset.sum_const_zero, Pi.zero_apply]
  have hsplit : splitSum N L b t μ gap poly =
      fun x => ∑ k ∈ (range N).filter (· ≤ K₀), term k x := by
    funext x
    rw [Finset.sum_filter_of_ne]
    · rfl
    · intro k hk hne
      exact hzero k hk (fun h => hne (by rw [h]; rfl))
  rw [hsplit, jet_sum hV _ _ (fun k _ => hterms k) w hx]
  refine (norm_sum_le _ _).trans ?_
  /- One term. -/
  have hXb : ∀ k ≤ K₀, ∀ c₁ : Fin k → Fin s, ‖complexIndependentJet w (X k c₁) x‖ ≤
      (2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) * (G + H * ε) := by
    intro k hk c₁
    have hPB := seqCoeff_jet_le hV hx L hbs c₁ μ hM hb
    have hPBT := seqCoeff_sub_jet_le hV hx L hbs hts c₁ μ hM hε hb ht hd
    have hP : 0 ≤ ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k := mul_nonneg (pow_nonneg hℓ k) (pow_nonneg h2M k)
    have hA := norm_independentJet_mul_uniform hV (hgaps k c₁) (seqCoeff_smooth L hbs c₁ μ)
      hG hP hx (hgap k hk c₁) hPB w hw
    have hB := norm_independentJet_mul_uniform hV (hpolys k c₁)
      ((seqCoeff_smooth L hbs c₁ μ).sub (seqCoeff_smooth L hts c₁ μ))
      hH (mul_nonneg (pow_nonneg hℓ k)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h2M k)) hε)) hx
      (hpoly k hk c₁) hPBT w hw
    have hadd := jet_add hV ((hgaps k c₁).mul (seqCoeff_smooth L hbs c₁ μ))
      ((hpolys k c₁).mul ((seqCoeff_smooth L hbs c₁ μ).sub (seqCoeff_smooth L hts c₁ μ))) w hx
    change ‖complexIndependentJet w (fun x => gap k c₁ x * seqCoeff L b c₁ μ x +
      poly k c₁ x * (seqCoeff L b c₁ μ x - seqCoeff L t c₁ μ x)) x‖ ≤ _
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc _ ≤ (2 : ℝ) ^ r * G * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) +
          (2 : ℝ) ^ r * H * (ℓ ^ k * ((k : ℝ) * ((2 : ℝ) ^ r * M) ^ k * ε)) := add_le_add hA hB
      _ = (2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (G + k * (H * ε)) := by ring
      _ ≤ (2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * ((1 + k) * (G + H * ε)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hP)
          nlinarith [mul_nonneg hH hε, mul_nonneg hk0 hG]
      _ = _ := by ring
  have htermb : ∀ k ∈ (range N).filter (· ≤ K₀), ‖complexIndependentJet w (term k) x‖ ≤
      (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k)) * (G + H * ε) := by
    intro k hk
    have hkK : k ≤ K₀ := (Finset.mem_filter.mp hk).2
    change ‖complexIndependentJet w (fun y => (1 / (k.factorial : ℂ)) *
      ∑ c₁ : Fin k → Fin s, X k c₁ y) x‖ ≤ _
    rw [jet_const_mul hV _ (hsums k) w hx, norm_mul,
      jet_sum hV _ _ (fun c₁ _ => hXs k c₁) w hx]
    have hfac : ‖(1 / (k.factorial : ℂ))‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_natCast]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos k)
    have hsum : ‖∑ c₁ : Fin k → Fin s, complexIndependentJet w (X k c₁) x‖ ≤
        (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) * (G + H * ε)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ c₁ : Fin k → Fin s, ‖complexIndependentJet w (X k c₁) x‖
          ≤ ∑ _c₁ : Fin k → Fin s,
              (2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) * (G + H * ε) :=
            Finset.sum_le_sum fun c₁ _ => hXb k hkK c₁
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin]
            push_cast
            ring
    have hnn : 0 ≤ (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) *
        (G + H * ε)) := mul_nonneg (by positivity) (mul_nonneg (hbase k) hGHε)
    calc ‖(1 / (k.factorial : ℂ))‖ * ‖∑ c₁ : Fin k → Fin s, complexIndependentJet w (X k c₁) x‖
        ≤ 1 * ((s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k) *
            (G + H * ε))) := mul_le_mul hfac hsum (norm_nonneg _) zero_le_one
      _ = _ := by ring
  calc ∑ k ∈ (range N).filter (· ≤ K₀), ‖complexIndependentJet w (term k) x‖
      ≤ ∑ k ∈ (range N).filter (· ≤ K₀),
          (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k)) *
            (G + H * ε) := Finset.sum_le_sum htermb
    _ ≤ ∑ k ∈ range (K₀ + 1),
          (s : ℝ) ^ k * ((2 : ℝ) ^ r * (ℓ ^ k * ((2 : ℝ) ^ r * M) ^ k) * (1 + k)) *
            (G + H * ε) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
        · intro k _ _
          exact mul_nonneg (mul_nonneg (by positivity) (hbase k)) hGHε
    _ = _ := by rw [splitConstant, Finset.sum_mul]

#print axioms seqCoeff_jet_le
#print axioms seqCoeff_sub_jet_le
#print axioms splitSum_jet_le

end Hilbert16.CleanRoom.PositiveAnalytic
