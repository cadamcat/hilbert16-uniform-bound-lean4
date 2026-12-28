import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorRoomPoint
import Hilbert16.ExponentialMonomial.TaylorTermJets
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Exponentially linear jet bounds of Taylor terms

The jet bound of one Taylor term is a product of constants, of powers of the
factor, background and scale jet bounds, and of the two exponential values.
When the factor and background bounds are at most `exp Λ`, the scale bound is
exponentially linear, and the exponential values are at most `exp (P Λ)` and
`exp (M Λ)`, the whole bound is exponentially linear in `Λ`, with a constant
depending only on the term and the word length.
Source: 04-calculus.tex:101–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The real shape of the jet bound of one Taylor term. -/
def termBoundShape (c : ℝ) (nf : ℕ) (P Mu : ℝ) (N : ℕ) (Bf B S eb er : ℝ) : ℝ :=
  (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf) ^ nf) *
    ((N.factorial : ℝ) * ((2 : ℝ) ^ N * P * B + 1) ^ N * eb)) *
    ((N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * Mu * S + 1) ^ N * er)

theorem termBoundShape_expLin {X : Type*} {Λ : X → ℝ} (hΛ : ∀ x, 1 ≤ Λ x)
    {c P Mu : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hMu : 0 ≤ Mu) (nf N : ℕ)
    {Bf B S eb er : X → ℝ}
    (hBf0 : ∀ x, 0 ≤ Bf x) (hBf : ∀ x, Bf x ≤ Real.exp (Λ x))
    (hB0 : ∀ x, 0 ≤ B x) (hB : ∀ x, B x ≤ Real.exp (Λ x))
    (hS0 : ∀ x, 0 ≤ S x) (hS : ExpLin Λ S)
    (heb0 : ∀ x, 0 ≤ eb x) (heb : ∀ x, eb x ≤ Real.exp (P * Λ x))
    (her0 : ∀ x, 0 ≤ er x) (her : ∀ x, er x ≤ Real.exp (Mu * Λ x)) :
    ExpLin Λ (fun x => termBoundShape c nf P Mu N (Bf x) (B x) (S x) (eb x) (er x)) := by
  have hΛ0 : ∀ x, 0 ≤ Λ x := fun x => le_trans zero_le_one (hΛ x)
  have h2 : (0 : ℝ) ≤ 2 ^ N := by positivity
  have hfac : (0 : ℝ) ≤ N.factorial := Nat.cast_nonneg _
  have k2 := ExpLin.const hΛ ((2 : ℝ) ^ N)
  have kfac := ExpLin.const hΛ (N.factorial : ℝ)
  have eBf : ExpLin Λ Bf := ⟨1, zero_le_one, fun x => by rw [one_mul]; exact hBf x⟩
  have eB : ExpLin Λ B := ⟨1, zero_le_one, fun x => by rw [one_mul]; exact hB x⟩
  have eeb : ExpLin Λ eb := ⟨P, hP, heb⟩
  have eer : ExpLin Λ er := ⟨Mu, hMu, her⟩
  -- the factor block
  have f1 : ExpLin Λ (fun x => ((2 : ℝ) ^ N * Bf x) ^ nf) :=
    ExpLin.pow hΛ0 (fun x => mul_nonneg h2 (hBf0 x)) (ExpLin.mul hΛ0 (fun _ => h2) k2 eBf) nf
  have f2 : ExpLin Λ (fun x => (2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf x) ^ nf) :=
    ExpLin.mul hΛ0 (fun _ => mul_nonneg h2 hc) (ExpLin.const hΛ _) f1
  -- the background block
  have g1 : ExpLin Λ (fun x => ((2 : ℝ) ^ N * P * B x + 1) ^ N) :=
    ExpLin.pow hΛ0 (fun x => by have := hB0 x; positivity)
      (ExpLin.add hΛ (ExpLin.mul hΛ0 (fun _ => mul_nonneg h2 hP) (ExpLin.const hΛ _) eB)
        (ExpLin.const hΛ 1)) N
  have g2 : ExpLin Λ (fun x => (N.factorial : ℝ) * ((2 : ℝ) ^ N * P * B x + 1) ^ N * eb x) :=
    ExpLin.mul hΛ0 (fun x => mul_nonneg hfac (by have := hB0 x; positivity))
      (ExpLin.mul hΛ0 (fun _ => hfac) kfac g1) eeb
  -- the scale block
  have s1 : ExpLin Λ (fun x => (((2 : ℝ) ^ N) ^ 2 * Mu * S x + 1) ^ N) :=
    ExpLin.pow hΛ0 (fun x => by have := hS0 x; positivity)
      (ExpLin.add hΛ (ExpLin.mul hΛ0 (fun _ => by positivity) (ExpLin.const hΛ _) hS)
        (ExpLin.const hΛ 1)) N
  have s2 : ExpLin Λ (fun x => (N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * Mu * S x + 1) ^ N * er x) :=
    ExpLin.mul hΛ0 (fun x => mul_nonneg hfac (by have := hS0 x; positivity))
      (ExpLin.mul hΛ0 (fun _ => hfac) kfac s1) eer
  -- assemble
  have a1 := ExpLin.mul hΛ0 (fun _ => h2) k2 (ExpLin.mul hΛ0 (fun _ => h2) k2
    (ExpLin.mul hΛ0 (fun x => by have := hBf0 x; positivity) f2 g2))
  have a2 := ExpLin.mul hΛ0
    (fun x => by have := hBf0 x; have := hB0 x; have := heb0 x; positivity) a1 s2
  refine a2.mono fun x => le_of_eq ?_
  simp only [termBoundShape]
  ring

theorem TaylorRoom.termJetBound_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)
    (τ : TaylorTerm m band.val) (N : ℕ) (Bf B S : ℝ) (x : ComplexSpace (n + k)) :
    R.termJetBound τ N Bf B S x =
      termBoundShape ‖τ.coeff‖ τ.factors.length (∑ l, (τ.background l : ℝ)) (∑ l, |τ.rate l|) N
        Bf B S ‖Complex.exp (R.backgroundExponent τ x)‖ ‖Complex.exp (R.rateExponent τ x)‖ :=
  rfl

end Hilbert16.ExponentialMonomial

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem termBoundShape_mono {c P Mu : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hMu : 0 ≤ Mu) {nf N : ℕ}
    {Bf B S eb er eb' er' : ℝ} (hBf : 0 ≤ Bf) (hB : 0 ≤ B) (hS : 0 ≤ S) (heb : 0 ≤ eb)
    (her : 0 ≤ er) (hebb : eb ≤ eb') (herr : er ≤ er') :
    termBoundShape c nf P Mu N Bf B S eb er ≤ termBoundShape c nf P Mu N Bf B S eb' er' := by
  unfold termBoundShape
  have h2 : (0 : ℝ) ≤ 2 ^ N := by positivity
  have hfac : (0 : ℝ) ≤ N.factorial := Nat.cast_nonneg _
  have hX : 0 ≤ (2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf) ^ nf :=
    mul_nonneg (mul_nonneg h2 hc) (pow_nonneg (mul_nonneg h2 hBf) _)
  have hY : 0 ≤ (N.factorial : ℝ) * ((2 : ℝ) ^ N * P * B + 1) ^ N :=
    mul_nonneg hfac (pow_nonneg (by nlinarith [mul_nonneg (mul_nonneg h2 hP) hB]) _)
  have hZ : 0 ≤ (N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * Mu * S + 1) ^ N :=
    mul_nonneg hfac (pow_nonneg (by nlinarith [mul_nonneg (mul_nonneg (pow_nonneg h2 2) hMu) hS]) _)
  have hYe := mul_le_mul_of_nonneg_left hebb hY
  have hZe := mul_le_mul_of_nonneg_left herr hZ
  have hA : 0 ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf) ^ nf)) :=
    mul_nonneg h2 (mul_nonneg h2 hX)
  calc _ = ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf) ^ nf))) *
        ((N.factorial : ℝ) * ((2 : ℝ) ^ N * P * B + 1) ^ N * eb) *
        ((N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * Mu * S + 1) ^ N * er) := by ring
    _ ≤ ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * c * ((2 : ℝ) ^ N * Bf) ^ nf))) *
        ((N.factorial : ℝ) * ((2 : ℝ) ^ N * P * B + 1) ^ N * eb') *
        ((N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * Mu * S + 1) ^ N * er') :=
        mul_le_mul (mul_le_mul_of_nonneg_left hYe hA) hZe (mul_nonneg hZ her)
          (mul_nonneg hA (mul_nonneg hY (heb.trans hebb)))
    _ = _ := by ring

/-- The scale jet bound from background bounds `exp G` and value bounds `exp (Y + 1)`. -/
def scaleGrowthBound (F : FlagSignature m k) (N : ℕ) (G Y : ℝ) : ℝ :=
  (scaleJetConst F N * Real.exp G * Real.exp (Y + 1)) ^ ((2 * (N + 1)) ^ m)

/-- The jet bound of one term at factor and background log bound `G` and
scale size `Y`. -/
def termGrowthBound {d : ℕ} (F : FlagSignature m k) (τ : TaylorTerm m d) (N : ℕ) (G Y : ℝ) : ℝ :=
  termBoundShape ‖τ.coeff‖ τ.factors.length (∑ l, (τ.background l : ℝ)) (∑ l, |τ.rate l|) N
    (Real.exp G) (Real.exp G) (scaleGrowthBound F N G Y)
    (Real.exp ((∑ l, (τ.background l : ℝ)) * Y)) (Real.exp ((∑ l, |τ.rate l|) * Y))

/-- The jet bound of a list of terms. -/
def taylorGrowthBound {d : ℕ} (F : FlagSignature m k) (terms : List (TaylorTerm m d)) (N : ℕ)
    (G Y : ℝ) : ℝ :=
  (terms.map fun τ => termGrowthBound F τ N G Y).sum

theorem scaleGrowthBound_nonneg (F : FlagSignature m k) (N : ℕ) (G Y : ℝ) :
    0 ≤ scaleGrowthBound F N G Y := by
  unfold scaleGrowthBound
  have := one_le_scaleJetConst F N
  positivity

/-- The jet bound of a list of terms is exponentially linear in `G + Y + 1`
with a constant depending only on the terms and the word length. -/
theorem taylorGrowthBound_expLin {d : ℕ} (F : FlagSignature m k) (terms : List (TaylorTerm m d))
    (N : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ G Y : ℝ, 0 ≤ G → 0 ≤ Y →
      taylorGrowthBound F terms N G Y ≤ Real.exp (a * (G + Y + 1)) := by
  let X := {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2}
  let Λ : X → ℝ := fun p => p.1.1 + p.1.2 + 1
  have hΛ : ∀ p, 1 ≤ Λ p := fun p => by have := p.2.1; have := p.2.2; simp only [Λ]; linarith
  have hΛ0 : ∀ p, 0 ≤ Λ p := fun p => le_trans zero_le_one (hΛ p)
  have hG : ∀ p : X, p.1.1 ≤ Λ p := fun p => by have := p.2.2; simp only [Λ]; linarith
  have hY : ∀ p : X, p.1.2 + 1 ≤ Λ p := fun p => by have := p.2.1; simp only [Λ]; linarith
  have hscale : ExpLin Λ (fun p => scaleGrowthBound F N p.1.1 p.1.2) := by
    have hκ := one_le_scaleJetConst F N
    refine ExpLin.pow hΛ0 (fun p => by positivity) ?_ _
    refine ExpLin.mul hΛ0 (fun p => by positivity) (ExpLin.mul hΛ0 (fun _ => by positivity)
      (ExpLin.const hΛ _) ⟨1, zero_le_one, fun p => ?_⟩) ⟨1, zero_le_one, fun p => ?_⟩
    · rw [one_mul]; exact Real.exp_le_exp.mpr (hG p)
    · rw [one_mul]; exact Real.exp_le_exp.mpr (hY p)
  have hterm : ∀ τ ∈ terms, ExpLin Λ (fun p => termGrowthBound F τ N p.1.1 p.1.2) := by
    intro τ _
    have hP : (0 : ℝ) ≤ ∑ l, (τ.background l : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hMu : (0 : ℝ) ≤ ∑ l, |τ.rate l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact termBoundShape_expLin hΛ (norm_nonneg _) hP hMu _ _
      (fun _ => (Real.exp_pos _).le) (fun p => Real.exp_le_exp.mpr (hG p))
      (fun _ => (Real.exp_pos _).le) (fun p => Real.exp_le_exp.mpr (hG p))
      (fun p => scaleGrowthBound_nonneg F N _ _) hscale
      (fun _ => (Real.exp_pos _).le)
      (fun p => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hY p]) hP))
      (fun _ => (Real.exp_pos _).le)
      (fun p => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hY p]) hMu))
  obtain ⟨a, ha, h⟩ := ExpLin.list_sum hΛ terms hterm
  exact ⟨a, ha, fun G Y hG0 hY0 => h ⟨(G, Y), hG0, hY0⟩⟩

/-- Jet bounds of a finite sum of smooth functions, along the sublists of a word. -/
theorem subJetBound_list_sum {d : ℕ} {ι : Type*} (L : List ι) {f : ι → ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)} {A : ι → ℝ}
    (hA : ∀ i ∈ L, SubJetBound (f i) x w (A i)) :
    SubJetBound (fun y => (L.map fun i => f i y).sum) x w (L.map A).sum := by
  induction L with
  | nil => simpa using subJetBound_const (0 : ℂ) x w
  | cons a L ih =>
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map fun i => f i y).sum) U := by
      have : ∀ L' : List ι, (∀ i ∈ L', ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) →
          ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L'.map fun i => f i y).sum) U := by
        intro L' hL'
        induction L' with
        | nil => simpa using contDiffOn_const
        | cons c L' ih' =>
          simpa only [List.map_cons, List.sum_cons] using
            (hL' c List.mem_cons_self).add (ih' fun i hi => hL' i (List.mem_cons_of_mem _ hi))
      exact this L fun i hi => hf i (List.mem_cons_of_mem _ hi)
    have h := subJetBound_add hU (hf a List.mem_cons_self) hsm hx (hA a List.mem_cons_self)
      (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) (fun i hi => hA i (List.mem_cons_of_mem _ hi)))
    simpa only [List.map_cons, List.sum_cons] using h

namespace TaylorRoom

variable {R' : PacketRequest m n k b} {T : PacketTest F n b R'} {C : PacketCore Tag F n b}
  (E : PacketEvaluation C T) {sign : Bool} {band : Fin m}
  {terms : List (TaylorTerm m band.val)} (Rm : TaylorRoom C sign band terms)

include E in
/-- The jets of a Taylor raw at a test input are bounded by the growth bound
of its terms, from the base factor and background jets (`exp G`), the later
scales (`exp (Y + 1)`), the backgrounds (`Y`) and the real parts of the later
scales (`Y`). -/
theorem jet_le_growthBound (hlift : Rm.room.lift = E.lift sign band) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) (hx : T.input z ∈ Rm.domain)
    (w : List (ComplexDerivativeSlot (n + k))) {G Y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hfac : ∀ f : termFactors terms,
      z ∈ E.backgroundRawDomain f.1.1 sign ⟨band.castSucc, f.1.2⟩ ∧
      ∀ v, v.Sublist w → ‖(E.backgroundRaw f.1.1 sign ⟨band.castSucc, f.1.2⟩).jet v z‖ ≤
        Real.exp G)
    (hbgj : ∀ l v, v.Sublist w → ‖(E.background sign band l).jet v z‖ ≤ Real.exp G)
    (hscale : ∀ l, band ≤ l → ‖(T.geometry.determination sign band).scale l z‖ ≤ Real.exp (Y + 1))
    (hbgv : ∀ τ ∈ terms, ∀ l, τ.background l ≠ 0 →
      ((T.geometry.determination sign band).background z l).re ≤ Y)
    (hre : ∀ l, band ≤ l → |((T.geometry.determination sign band).scale l z).re| ≤ Y) :
    ‖complexIndependentJet w Rm.value (T.input z)‖ ≤ taylorGrowthBound F terms w.length G Y := by
  have hxroom : T.input z ∈ Rm.room.domain := ((Rm.mem_domain _).mp hx).1
  have hB : ∀ l, SubJetBound (fun y => (C.background sign band l).value (Rm.room.background l) y)
      (T.input z) w (Real.exp G) := fun l v hv => by
    rw [Rm.background_jet_at E hlift hz hxroom l v]
    exact hbgj l v hv
  have hval : ∀ i, band ≤ i → ‖Rm.room.scaleValue i (T.input z)‖ ≤ Real.exp (Y + 1) := by
    intro i hi
    rw [Rm.scaleValue_at E hlift hz hxroom i]
    exact hscale i hi
  have hG1 : 1 ≤ Real.exp G := Real.one_le_exp hG
  have hY1 : 1 ≤ Real.exp (Y + 1) := Real.one_le_exp (by linarith)
  have hS : ∀ l, band ≤ l → SubJetBound (Rm.room.scaleValue l) (T.input z) w
      (scaleGrowthBound F w.length G Y) := by
    intro l hl
    refine (currentRoom_scale_subJetBound Rm.room hxroom w hG1 hY1 band (fun i _ => hB i)
      hval l hl).mono ?_
    unfold scaleGrowthBound
    have hκ := one_le_scaleJetConst F w.length
    have hbase : 1 ≤ scaleJetConst F w.length * Real.exp G * Real.exp (Y + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hG1) hY1
    exact pow_le_pow_right₀ hbase (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hF : ∀ f : termFactors terms,
      SubJetBound (fun y => Rm.factorValue y f) (T.input z) w (Real.exp G) := fun f v hv => by
    rw [Rm.factor_jet_at E hlift hx f (hfac f).1 v]
    exact (hfac f).2 v hv
  have hterm : ∀ τ ∈ terms.attach, SubJetBound (fun y => Rm.termValue y τ.1 τ.2) (T.input z) w
      (termGrowthBound F τ.1 w.length G Y) := by
    intro τ _
    refine (Rm.termValue_subJetBound τ.1 τ.2 hx w hG1 (Real.exp_pos _).le
      (scaleGrowthBound_nonneg F _ _ _) hF hB hS).mono ?_
    rw [termJetBound_eq]
    unfold termGrowthBound
    have hP : (0 : ℝ) ≤ ∑ l, (τ.1.background l : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hMu : (0 : ℝ) ≤ ∑ l, |τ.1.rate l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine termBoundShape_mono (norm_nonneg _) hP hMu (Real.exp_pos _).le (Real.exp_pos _).le
      (scaleGrowthBound_nonneg F _ _ _) (norm_nonneg _) (norm_nonneg _) ?_ ?_
    · -- background exponential
      rw [Complex.norm_exp, Real.exp_le_exp]
      unfold backgroundExponent
      rw [Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Rm.background_at E hlift hz hxroom l, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      by_cases hl : τ.1.background l = 0
      · rw [hl]; simp
      · exact mul_le_mul_of_nonneg_left (hbgv τ.1 τ.2 l hl) (Nat.cast_nonneg _)
    · -- rate exponential
      rw [Complex.norm_exp, Real.exp_le_exp]
      unfold rateExponent
      rw [Complex.neg_re, Complex.re_sum]
      have hle : ∀ l ∈ Finset.univ.filter (band ≤ ·),
          -(((τ.1.rate l : ℂ) * Complex.exp ((C.logarithm sign band l).value
            (Rm.room.logarithm l) (T.input z))).re) ≤ |τ.1.rate l| * Y := by
        intro l hl
        have hbl : band ≤ l := (Finset.mem_filter.mp hl).2
        have hsv : Complex.exp ((C.logarithm sign band l).value (Rm.room.logarithm l) (T.input z)) =
            (T.geometry.determination sign band).scale l z :=
          Rm.scaleValue_at E hlift hz hxroom l
        rw [hsv, Complex.re_ofReal_mul]
        calc -(τ.1.rate l * ((T.geometry.determination sign band).scale l z).re)
            ≤ |τ.1.rate l * ((T.geometry.determination sign band).scale l z).re| := neg_le_abs _
          _ = |τ.1.rate l| * |((T.geometry.determination sign band).scale l z).re| := abs_mul _ _
          _ ≤ |τ.1.rate l| * Y := mul_le_mul_of_nonneg_left (hre l hbl) (abs_nonneg _)
      calc -∑ l ∈ Finset.univ.filter (band ≤ ·), ((τ.1.rate l : ℂ) *
            Complex.exp ((C.logarithm sign band l).value (Rm.room.logarithm l) (T.input z))).re
          = ∑ l ∈ Finset.univ.filter (band ≤ ·), -(((τ.1.rate l : ℂ) *
            Complex.exp ((C.logarithm sign band l).value (Rm.room.logarithm l) (T.input z))).re) := by
            rw [Finset.sum_neg_distrib]
        _ ≤ ∑ l ∈ Finset.univ.filter (band ≤ ·), |τ.1.rate l| * Y := Finset.sum_le_sum hle
        _ ≤ ∑ l, |τ.1.rate l| * Y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (abs_nonneg _) hY)
        _ = (∑ l, |τ.1.rate l|) * Y := by rw [Finset.sum_mul]
  have hsum := subJetBound_list_sum terms.attach Rm.domain_open
    (fun τ _ => Rm.termValue_smooth τ.1 τ.2) hx hterm
  have h := hsum w (List.Sublist.refl w)
  have heq : (terms.attach.map fun τ => termGrowthBound F τ.1 w.length G Y).sum =
      taylorGrowthBound F terms w.length G Y := by
    unfold taylorGrowthBound
    congr 1
    exact List.attach_map_val (l := terms) (f := fun τ => termGrowthBound F τ w.length G Y)
  rw [heq] at h
  exact h

end TaylorRoom

end Hilbert16.ExponentialMonomial
