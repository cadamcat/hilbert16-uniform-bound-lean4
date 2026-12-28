import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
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
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeContributions
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeMultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ProductSourceRetention
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.DerivOccurrences
import Hilbert16.OwningSymbols.Pending.SourceLossCut
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Label bounds of derivative tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem bandRoom_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

private theorem jet_transport {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (h ▸ E).jet word z = E.jet word z := by
  subst h
  rfl

private theorem lift_transport {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by
  subst h
  rfl

/-- Two evaluations of one lifted function, at the same retained lift, have the
same independent jets at every common domain point. -/
private theorem sameLift_jet_eq {d : ℕ} {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ}
    {input : ℂ → ComplexSpace d}
    (E₁ : LiftedEvaluation g D₁ input) (E₂ : LiftedEvaluation g D₂ input)
    (hlift : E₁.lift = E₂.lift) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂)
    (word : List (ComplexDerivativeSlot d)) :
    E₁.jet word z = E₂.jet word z := by
  obtain ⟨_, r₁, _, hz₁W, htag₁, hloc₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨_, r₂, _, hz₂W, htag₂, hloc₂⟩ := E₂.locally_represented z hz₂
  have h1 := (hloc₁ z ⟨hz₁W, hz₁⟩).2 word
  have h2 := (hloc₂ z ⟨hz₂W, hz₂⟩).2 word
  have hrep := representative_jet_eq g
      ⟨r₁, (hloc₁ z ⟨hz₁W, hz₁⟩).1, htag₁⟩
      ⟨r₂, (hloc₂ z ⟨hz₂W, hz₂⟩).1, htag₂.trans hlift.symm⟩ word
  exact h1.trans (hrep.trans h2.symm)

/-- An additive `log 2` is absorbed once the scale is at least one and the
exceptional term is nonnegative. -/
private theorem logPlusNorm_growth_absorb {K S E : ℝ} (hE : 0 ≤ E) (hS : (1 : ℝ) ≤ S)
    {z w : ℂ} (hz : logPlusNorm z ≤ K * S + K * E) (hw : logPlusNorm w ≤ K * S + K * E) :
    logPlusNorm (z + w) ≤ (K + Real.log 2) * S + (K + Real.log 2) * E := by
  have hKL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have henv : max (logPlusNorm z) (logPlusNorm w) ≤ K * S + K * E := max_le hz hw
  have hone : (1 : ℝ) ≤ S + E := le_trans hS (le_add_of_nonneg_right hE)
  have hmul : Real.log 2 * 1 ≤ Real.log 2 * (S + E) :=
    mul_le_mul_of_nonneg_left hone hKL
  have habs : Real.log 2 + (K * S + K * E) ≤
      (K + Real.log 2) * S + (K + Real.log 2) * E := by
    have hL : K * S + K * E = K * (S + E) := by ring
    have hR : (K + Real.log 2) * S + (K + Real.log 2) * E =
        (K + Real.log 2) * (S + E) := by ring
    rw [hL, hR]
    linarith [hmul]
  calc
    logPlusNorm (z + w) ≤ Real.log 2 + max (logPlusNorm z) (logPlusNorm w) :=
      logPlusNorm_add_le z w
    _ ≤ Real.log 2 + (K * S + K * E) := add_le_add le_rfl henv
    _ ≤ (K + Real.log 2) * S + (K + Real.log 2) * E := habs

/-- Jets of a sum of lifted functions split on the common domain. -/
private theorem addJet_eq {d : ℕ} {F G : LiftedFunction Tag d} (r : AddRep F G)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ (liftedAdd F G).domain r) :
    complexIndependentJet word ((liftedAdd F G).value r) x =
      complexIndependentJet word (F.value r.repF) x +
        complexIndependentJet word (G.value r.repG) x := by
  have hD : IsOpen ((liftedAdd F G).domain r) := (liftedAdd F G).domain_open r
  have hval : (liftedAdd F G).value r =
      fun y => F.value r.repF y + G.value r.repG y := rfl
  rw [hval]
  refine complexIndependentJet_add_all word (F.value r.repF) (G.value r.repG)
      ((liftedAdd F G).domain r) hD ?_ ?_ x hx
  · intro u y hy
    exact smooth_jets_differentiable (F.value r.repF) (F.domain r.repF)
      (F.domain_open r.repF) (F.smooth r.repF) u y hy.1
  · intro u y hy
    exact smooth_jets_differentiable (G.value r.repG) (G.domain r.repG)
      (G.domain_open r.repG) (G.smooth r.repG) u y hy.2

/-- Jets of a constant lifted function. -/
private theorem constJet_eq {d : ℕ} (c : ℂ) (r : Tag)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word ((liftedConstant Tag d c).value r) x =
      if word = [] then c else 0 := by
  have hval : (liftedConstant Tag d c).value r = fun _ => c := rfl
  rw [hval]
  by_cases hw : word = []
  · subst hw
    rfl
  · rw [ite_eq_right hw]
    exact complexIndependentJet_const word c x hw

/-- A constant factor passes through every independent jet. -/
private theorem constMulJet_eq {d : ℕ} {g : LiftedFunction Tag d} (c : ℂ)
    (r : AddRep (liftedConstant Tag d c) g) (word : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d}
    (hx : x ∈ (liftedMul (liftedConstant Tag d c) g).domain r) :
    complexIndependentJet word ((liftedMul (liftedConstant Tag d c) g).value r) x =
      c * complexIndependentJet word (g.value r.repG) x := by
  have hD : IsOpen ((liftedMul (liftedConstant Tag d c) g).domain r) :=
    (liftedMul (liftedConstant Tag d c) g).domain_open r
  have hval : (liftedMul (liftedConstant Tag d c) g).value r =
      fun y => c * g.value r.repG y := by
    funext y
    rfl
  rw [hval]
  refine complexIndependentJet_const_mul word c (g.value r.repG)
      ((liftedMul (liftedConstant Tag d c) g).domain r) hD ?_ ?_ x hx
  · intro u y hy
    exact smooth_jets_differentiable (fun y => c * g.value r.repG y) (g.domain r.repG)
      (g.domain_open r.repG)
      ((contDiffOn_const (c := c)).mul (g.smooth r.repG)) u y hy.2
  · intro u y hy
    exact smooth_jets_differentiable (g.value r.repG) (g.domain r.repG)
      (g.domain_open r.repG) (g.smooth r.repG) u y hy.2

/-- The jet of a raw product is the Leibniz sum over its finite fiber. -/
private theorem rawProductJet_eq
    {A B : RawCoefficientFamily Tag m n k b} {sign : Bool}
    {d : Fin (m + 1)} {μ : Space d.val}
    (R : RawProductRepresentative A B sign d μ)
    (word : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) :
    complexIndependentJet word ((liftedRawProduct A B sign d μ).value R) x =
      ∑ p : RawProductIndex A B sign d μ,
        (((wordSplits word).map fun q =>
          complexIndependentJet q.1
              ((A.raw sign ⟨d, p.val.1⟩).value (R.left p)) x *
            complexIndependentJet q.2
              ((B.raw sign ⟨d, p.val.2⟩).value (R.right p)) x).sum) := by
  classical
  set F : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨d, p.val.1⟩).value (R.left p) y
  set G : RawProductIndex A B sign d μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨d, p.val.2⟩).value (R.right p) y
  have hval : (liftedRawProduct A B sign d μ).value R =
      fun y => ∑ p : RawProductIndex A B sign d μ, F p y * G p y := rfl
  have hD : IsOpen R.domain := R.domain_open
  have hFdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (F p)) y := by
    intro p u y hy
    exact smooth_jets_differentiable _ _
      ((A.raw sign ⟨d, p.val.1⟩).domain_open (R.left p))
      ((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)) u y
      (((R.mem_domain y).mp hy p).1)
  have hGdiff : ∀ (p : RawProductIndex A B sign d μ)
      (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain → DifferentiableAt ℝ (complexIndependentJet u (G p)) y := by
    intro p u y hy
    exact smooth_jets_differentiable _ _
      ((B.raw sign ⟨d, p.val.2⟩).domain_open (R.right p))
      ((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)) u y
      (((R.mem_domain y).mp hy p).2)
  have hprod : ∀ p ∈ (Finset.univ : Finset (RawProductIndex A B sign d μ)),
      ∀ (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      y ∈ R.domain →
        DifferentiableAt ℝ (complexIndependentJet u (fun z => F p z * G p z)) y := by
    intro p _ u y hy
    exact smooth_jets_differentiable (fun z => F p z * G p z) R.domain hD
      ((((A.raw sign ⟨d, p.val.1⟩).smooth (R.left p)).mono
          (fun t ht => ((R.mem_domain t).mp ht p).1)).mul
        (((B.raw sign ⟨d, p.val.2⟩).smooth (R.right p)).mono
          (fun t ht => ((R.mem_domain t).mp ht p).2))) u y hy
  rw [hval]
  have hsum := complexIndependentJet_finsum
      (Finset.univ : Finset (RawProductIndex A B sign d μ))
      (fun p y => F p y * G p y) R.domain hD hprod word x hx
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro p _
  exact complexIndependentJet_mul_all_explicit word (F p) (G p) R.domain hD
    (fun u y hy => hFdiff p u y hy) (fun u y hy => hGdiff p u y hy) x hx

/-- Jets along a right fold of lifted sums, read off the nested representatives. -/
private def foldContrib {d : ℕ} (P : Fin m → LiftedFunction Tag d) :
    ∀ qs : List (Fin m),
      (qs.foldr (fun q acc => liftedAdd (P q) acc)
        (liftedConstant Tag d 0)).Representative →
      List (ComplexDerivativeSlot d) → ComplexSpace d → ℂ
  | [], r, word, x =>
      complexIndependentJet word ((liftedConstant Tag d 0).value r) x
  | q :: qs, r, word, x =>
      complexIndependentJet word ((P q).value r.repF) x + foldContrib P qs r.repG word x

private theorem foldJet_eq {d : ℕ} (P : Fin m → LiftedFunction Tag d)
    (qs : List (Fin m))
    (r : (qs.foldr (fun q acc => liftedAdd (P q) acc)
      (liftedConstant Tag d 0)).Representative)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d}
    (hx : x ∈ (qs.foldr (fun q acc => liftedAdd (P q) acc)
      (liftedConstant Tag d 0)).domain r) :
    complexIndependentJet word
        ((qs.foldr (fun q acc => liftedAdd (P q) acc)
          (liftedConstant Tag d 0)).value r) x =
      foldContrib P qs r word x := by
  induction qs generalizing x with
  | nil =>
      rfl
  | cons q qs ih =>
      have hsplit := addJet_eq r word hx
      have htail := ih r.repG hx.2
      calc
        complexIndependentJet word ((liftedAdd (P q)
            (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0))).value r) x
          = complexIndependentJet word ((P q).value r.repF) x +
              complexIndependentJet word
                ((qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)).value
                  r.repG) x := hsplit
        _ = complexIndependentJet word ((P q).value r.repF) x +
              foldContrib P qs r.repG word x :=
            congrArg (fun t => complexIndependentJet word ((P q).value r.repF) x + t) htail

/-- Path defects agree when every jet agrees on an open neighborhood. -/
private theorem liftedDefect_jet_eq {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ input) (V₂ : LiftedEvaluation g₂ D₂ input)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ u : List (ComplexDerivativeSlot d), ∀ w ∈ U, V₁.jet u w = V₂.jet u w)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect V₁ word direction z = liftedDefect V₂ word direction z := by
  cases direction with
  | independent m₀ =>
    change V₁.jet ((m₀, true) :: word) z - Complex.I * V₁.jet ((m₀, false) :: word) z =
      V₂.jet ((m₀, true) :: word) z - Complex.I * V₂.jet ((m₀, false) :: word) z
    rw [hjet _ z hz, hjet _ z hz]
  | path =>
    have heq : V₁.jet word =ᶠ[𝓝 z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hjet word w hw
    change fderiv ℝ (V₁.jet word) z Complex.I - Complex.I * fderiv ℝ (V₁.jet word) z 1 =
      fderiv ℝ (V₂.jet word) z Complex.I - Complex.I * fderiv ℝ (V₂.jet word) z 1
    rw [heq.fderiv_eq]

private theorem ready_of_superset {m k : ℕ} {F : FlagSignature m k}
    {H H' : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hsub : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) (h : H'.Ready P u) :
    H.Ready P u :=
  fun e he => h e (hsub e he)

/-- A source for a weaker threshold is a source for every stronger threshold. -/
@[reducible] private def strengthenSource {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (s : PacketSource E sign j H) : PacketSource E sign j H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hready z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hready z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hready z.re hr)

private theorem complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  by_cases hw : word = []
  · subst hw
    rfl
  · exact complexIndependentJet_const word 0 x hw

private theorem complexIndependentJet_mul_zero_left {d : ℕ}
    (g : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun y => (0 : ℂ) * g y) x = 0 := by
  have hfun : (fun y => (0 : ℂ) * g y) = fun _ => (0 : ℂ) := by
    funext y
    rw [zero_mul]
  rw [hfun]
  exact complexIndependentJet_zero word x

private theorem complexIndependentJet_mul_zero_right {d : ℕ}
    (g : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (fun y => g y * (0 : ℂ)) x = 0 := by
  have hfun : (fun y => g y * (0 : ℂ)) = fun _ => (0 : ℂ) := by
    funext y
    rw [mul_zero]
  rw [hfun]
  exact complexIndependentJet_zero word x

/-- Jets are unchanged by transporting a lifted function along a definitional rewrite. -/
private theorem fn_jet_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (word : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet word (g.value r) x =
      complexIndependentJet word (g'.value (h ▸ r)) x := by
  subst h
  rfl

private theorem fn_domain_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (x : ComplexSpace d) :
    x ∈ g.domain r ↔ x ∈ g'.domain (h ▸ r) := by
  subst h
  rfl

private theorem fn_tag_cast {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) : g.tag r = g'.tag (h ▸ r) := by
  subst h
  rfl

private theorem norm_le_exp_logPlus (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖))]
  exact le_max_right 1 ‖z‖

/-- A source multiplied by a factor of controlled logarithmic size keeps the
same mechanism and cost, with a fixed fraction of the precision. -/
private theorem source_retainedProduct {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (_hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    ∃ s' : PacketSource E sign j H, s'.mechanism = s.mechanism ∧
      s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧
      s'.costLower = s.costLower ∧ s'.precision = lam * s.precision ∧
      s'.prefactor = s.prefactor * Real.exp c := by
  refine ⟨{ mechanism := s.mechanism,
             value := fun z => f z * s.value z,
             support := ?_,
             cost := s.cost,
             costLower := s.costLower,
             costLower_positive := s.costLower_positive,
             cost_comparison := ?_,
             cost_positive := ?_,
             prefactor := s.prefactor * Real.exp c,
             prefactor_positive := mul_pos s.prefactor_positive (Real.exp_pos c),
             precision := lam * s.precision,
             precision_positive := mul_pos hlam s.precision_positive,
             estimate := ?_ }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro z hz
    exact s.support (fun h => hz (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_comparison z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady hne
    exact s.cost_positive z hz hReady (fun h => hne (by simp [h]))
  · intro z hz hReady
    by_cases hv : s.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact le_of_lt (mul_pos (mul_pos s.prefactor_positive (Real.exp_pos c))
        (Real.exp_pos _))
    · have hfnorm : ‖f z‖ ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) :=
        (norm_le_exp_logPlus (f z)).trans (Real.exp_le_exp.mpr (hf z hz hReady hv))
      rw [norm_mul]
      calc ‖f z‖ * ‖s.value z‖
          ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
            mul_le_mul hfnorm (s.estimate z hz hReady) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = s.prefactor * Real.exp (((1 - lam) * s.precision * s.cost z + c) +
              (-s.precision * s.cost z)) := by
            rw [show Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  (s.prefactor * Real.exp (-s.precision * s.cost z)) =
                s.prefactor * (Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  Real.exp (-s.precision * s.cost z)) by ring,
              ← Real.exp_add]
        _ = (s.prefactor * Real.exp c) * Real.exp (-(lam * s.precision) * s.cost z) := by
            rw [show ((1 - lam) * s.precision * s.cost z + c) + (-s.precision * s.cost z)
                = -(lam * s.precision) * s.cost z + c by ring,
              Real.exp_add]
            ring

/-- The retained product named by `source_retainedProduct`. -/
@[reducible] private def retainedSource {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (_hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    PacketSource E sign j H where
  mechanism := s.mechanism
  value := fun z => f z * s.value z
  support := fun z hz => s.support (fun h => hz (by simp [h]))
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hReady hne =>
    s.cost_comparison z hz hReady (fun h => hne (by simp [h]))
  cost_positive := fun z hz hReady hne =>
    s.cost_positive z hz hReady (fun h => hne (by simp [h]))
  prefactor := s.prefactor * Real.exp c
  prefactor_positive := mul_pos s.prefactor_positive (Real.exp_pos c)
  precision := lam * s.precision
  precision_positive := mul_pos hlam s.precision_positive
  estimate := by
    intro z hz hReady
    by_cases hv : s.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact le_of_lt (mul_pos (mul_pos s.prefactor_positive (Real.exp_pos c))
        (Real.exp_pos _))
    · have hfnorm : ‖f z‖ ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) :=
        (norm_le_exp_logPlus (f z)).trans (Real.exp_le_exp.mpr (hf z hz hReady hv))
      rw [norm_mul]
      calc ‖f z‖ * ‖s.value z‖
          ≤ Real.exp ((1 - lam) * s.precision * s.cost z + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
            mul_le_mul hfnorm (s.estimate z hz hReady) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = s.prefactor * Real.exp (((1 - lam) * s.precision * s.cost z + c) +
              (-s.precision * s.cost z)) := by
            rw [show Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  (s.prefactor * Real.exp (-s.precision * s.cost z)) =
                s.prefactor * (Real.exp ((1 - lam) * s.precision * s.cost z + c) *
                  Real.exp (-s.precision * s.cost z)) by ring,
              ← Real.exp_add]
        _ = (s.prefactor * Real.exp c) * Real.exp (-(lam * s.precision) * s.cost z) := by
            rw [show ((1 - lam) * s.precision * s.cost z + c) + (-s.precision * s.cost z)
                = -(lam * s.precision) * s.cost z + c by ring,
              Real.exp_add]
            ring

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

/-- On a band room, once the reference logarithm dominates the buffer
denominator, the current scale has real part at least one. -/
private theorem scale_re_ge_one {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) {B : ℕ} (hB : G.bufferPower ≤ B)
    (hf : ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ B ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  set f := P.referenceLog j z.re
  have hf1 : 1 < f := G.reference_positive sign j j z.re hz.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have honef : (1 : ℝ) ≤ f := hf1.le
  have hbuf := G.retained_buffer sign j j z (le_refl j) hz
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
      _ ≤ f * f ^ B / (Nat.factorial (B + 1) : ℝ) := by gcongr
  have hden : (2 : ℝ) ^ B * f ^ B ≤ Real.exp f := htwo.trans hexp_ge
  have h1f : 1 + f ≤ 2 * f := by linarith
  have hbase : (1 : ℝ) ≤ 1 + f := by linarith
  have hpow1 : (1 + f) ^ G.bufferPower ≤ (1 + f) ^ B := pow_le_pow_right₀ hbase hB
  have hpow2 : (1 + f) ^ B ≤ (2 * f) ^ B := pow_le_pow_left₀ (by linarith) h1f B
  have hmul : (2 * f) ^ B = (2 : ℝ) ^ B * f ^ B := mul_pow _ _ _
  have hdiv : 1 ≤ Real.exp f / (1 + f) ^ G.bufferPower := by
    rw [le_div_iff₀ (by positivity)]
    calc 1 * (1 + f) ^ G.bufferPower = (1 + f) ^ G.bufferPower := one_mul _
      _ ≤ (1 + f) ^ B := hpow1
      _ ≤ (2 * f) ^ B := hpow2
      _ = (2 : ℝ) ^ B * f ^ B := hmul
      _ ≤ Real.exp f := hden
  calc (1 : ℝ) ≤ P.scale j z.re / (1 + f) ^ G.bufferPower := by
        rw [show P.scale j z.re = Real.exp f from rfl]
        exact hdiv
    _ ≤ ((G.determination sign j).scale j z).re := hbuf

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The lift an evaluation retains at a label's level: the band lift below the
terminal level, the terminal determination there. -/
private def levelLift {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool)
    (d : Fin (m + 1)) : Tag :=
  if h : (d : ℕ) < m then E.lift sign ⟨d, h⟩ else E.terminalLift sign

private theorem levelLift_castSucc {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) :
    levelLift E sign j.castSucc = E.lift sign j := by
  unfold levelLift
  rw [dif_pos (show (j.castSucc : ℕ) < m by simpa using j.isLt)]
  rfl

private theorem levelLift_last {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) :
    levelLift E sign (Fin.last m) = E.terminalLift sign := by
  unfold levelLift
  rw [dif_neg (by simp)]

/-- Every tail evaluation raw carries the lift of its label's level. -/
private theorem tail_raw_lift {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} (L : TailEvalOn S V E) (sign : Bool) (d : Fin (m + 1))
    (μ : Space d.val) : (L.raw sign ⟨d, μ⟩).lift = levelLift E sign d := by
  classical
  rcases Fin.eq_castSucc_or_eq_last d with ⟨j, rfl⟩ | rfl
  · rw [levelLift_castSucc]
    exact L.lift sign j μ
  · rw [levelLift_last]
    exact L.terminal_lift sign μ

/-- Below the owning band the derivative raw is the slot derivative of the tail,
so the derivative evaluation jet is the tail jet at the extended word. -/
private theorem slotJet_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E) (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hzL : z ∈ L.domain sign ⟨d, μ⟩)
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : d.val ≤ p.val)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z := by
  let label : PacketLabel m := ⟨d, μ⟩
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign label
  have hslot : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign label =
      liftedIndependentJet (T.atlas.raw sign label) [slot] := by
    unfold derivRaw
    rw [ite_eq_left (show label.1.val ≤ p.val from hlevel)]
    unfold derivSlotTerm
    exact if_pos hreach
  have hfun := hraw.trans hslot
  let Ev := hfun ▸ (L'.raw sign label)
  have hEvjet : Ev.jet word z = (L'.raw sign label).jet word z :=
    jet_transport hfun (L'.raw sign label) word z
  have hEvlift : Ev.lift = (L'.raw sign label).lift :=
    lift_transport hfun (L'.raw sign label)
  let slotE := liftedJetEvaluation (L.raw sign label) [slot]
  have hlift : Ev.lift = slotE.lift := by
    calc Ev.lift = (L'.raw sign label).lift := hEvlift
      _ = levelLift E sign d := tail_raw_lift L' sign d μ
      _ = (L.raw sign label).lift := (tail_raw_lift L sign d μ).symm
      _ = slotE.lift := (liftedJetEvaluation_lift (L.raw sign label) [slot]).symm
  have hjet := sameLift_jet_eq Ev slotE hlift hz' hzL word
  have hslotjet := liftedJetEvaluation_jet (L.raw sign label) word [slot] z
  exact hEvjet.symm.trans (hjet.trans hslotjet)

/-- An ambient jet of a tail representative is the tail evaluation jet. -/
private theorem tailRep_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} (L : TailEvalOn S₁ T.atlas E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {z : ℂ}
    (hz : z ∈ L.domain sign ⟨d, μ⟩)
    (r : RepresentativeAt (T.atlas.raw sign ⟨d, μ⟩)
      (L.raw sign ⟨d, μ⟩).lift ((A.test a).input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (L.raw sign ⟨d, μ⟩).jet word z =
      complexIndependentJet word
        ((T.atlas.raw sign ⟨d, μ⟩).value r.representative)
        ((A.test a).input z) :=
  evaluation_jet_at_representative (L.raw sign ⟨d, μ⟩) hz r word

/-- Bands from the owning band strictly below a band. -/
private def derivBands (j : Fin m) : List (Fin m) :=
  (bandsFrom p).toList.filter fun q => q.val < j.val

/-- Bands from the owning band strictly below a label's level. -/
private def derivBandsAt (x : PacketLabel m) : List (Fin m) :=
  (bandsFrom p).toList.filter fun q => q.val < x.1.val

private theorem mem_derivBandsAt {x : PacketLabel m} {q : Fin m}
    (hq : q ∈ derivBandsAt (p := p) x) : p ≤ q ∧ q.val < x.1.val := by
  unfold derivBandsAt at hq
  rw [List.mem_filter] at hq
  obtain ⟨hmem, hlt⟩ := hq
  rw [Finset.mem_toList] at hmem
  have hband : p ≤ q := by
    simpa only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  exact ⟨hband, of_decide_eq_true hlt⟩

private theorem derivBandsAt_empty {x : PacketLabel m} (h : x.1.val ≤ p.val) :
    derivBandsAt (p := p) x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hpq, hlt⟩ := mem_derivBandsAt hq
  exact lt_irrefl q.val (lt_of_lt_of_le hlt (le_trans h (Fin.le_def.mp hpq)))

private theorem derivBandsAt_length_nat (x : PacketLabel m) :
    (derivBandsAt (p := p) x).length ≤ m := by
  unfold derivBandsAt
  refine (List.length_filter_le (fun q : Fin m => decide (q.val < x.1.val))
    ((bandsFrom p).toList)).trans ?_
  rw [Finset.length_toList]
  simpa only [Fintype.card_fin] using Finset.card_le_univ (bandsFrom p)

private theorem derivBandsAt_length_le (x : PacketLabel m) :
    ((derivBandsAt (p := p) x).length : ℝ) ≤ m :=
  Nat.cast_le.mpr (derivBandsAt_length_nat (p := p) x)

/-- One mixed raw product at an output label. -/
private def derivPiece (sign : Bool) (label : PacketLabel m) (q : Fin m) :
    LiftedFunction Tag (n + k) :=
  liftedRawProduct (weightFamily T.atlas p π q)
    (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign label.1 label.2

/-- The mixed fold at an output band label. -/
private def derivFold (sign : Bool) (j : Fin m) (α : Space j.val) :
    LiftedFunction Tag (n + k) :=
  (derivBands (p := p) j).foldr (fun q acc => liftedAdd (derivPiece T slot σ sign ⟨j.castSucc, α⟩ q) acc)
    (liftedConstant Tag (n + k) 0)

/-- The mixed fold at an output label. -/
private def derivFoldAt (sign : Bool) (x : PacketLabel m) :
    LiftedFunction Tag (n + k) :=
  (derivBandsAt (p := p) x).foldr (fun q acc => liftedAdd (derivPiece T slot σ sign x q) acc)
    (liftedConstant Tag (n + k) 0)

/-- Above the owning band the derivative jet is the slot jet plus the jet of the
mixed fold, read on the representative supplied by the derivative evaluation. -/
private theorem highJet_fold {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E) (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hzL : z ∈ L.domain sign ⟨d, μ⟩)
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : ¬ d.val ≤ p.val)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    ∃ r : (derivFoldAt T slot σ sign ⟨d, μ⟩).Representative,
      (A.test a).input z ∈ (derivFoldAt T slot σ sign ⟨d, μ⟩).domain r ∧
      (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r = levelLift E sign d ∧
      (L'.raw sign ⟨d, μ⟩).jet word z =
        (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z +
          foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) (derivBandsAt (p := p) ⟨d, μ⟩) r word
            ((A.test a).input z) := by
  let label : PacketLabel m := ⟨d, μ⟩
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign label
  have hnot : ¬ label.1.val ≤ p.val := hlevel
  have hslot : derivSlotTerm T.atlas slot sign label =
      liftedIndependentJet (T.atlas.raw sign label) [slot] := by
    unfold derivSlotTerm
    exact ite_eq_left hreach
  have hhigh : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign label =
      liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label) := by
    unfold derivRaw
    rw [ite_eq_right hnot, hslot]
  have hfun := hraw.trans hhigh
  let Ev := hfun ▸ (L'.raw sign label)
  have hEvjet : Ev.jet word z = (L'.raw sign label).jet word z :=
    jet_transport hfun (L'.raw sign label) word z
  have hEvlift : Ev.lift = (L'.raw sign label).lift :=
    lift_transport hfun (L'.raw sign label)
  obtain ⟨Wset, r, hW, hzW, htag, hlocal⟩ := Ev.locally_represented z hz'
  have hin : (A.test a).input z ∈
      (liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label)).domain r :=
    (hlocal z ⟨hzW, hz'⟩).1
  have hjetR := (hlocal z ⟨hzW, hz'⟩).2 word
  have hsplit := addJet_eq r word hin
  have happ := congrFun (independentJet_append word [slot]
      ((T.atlas.raw sign label).value r.repF)) ((A.test a).input z)
  have hslotFun : (liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF =
      complexIndependentJet [slot] ((T.atlas.raw sign label).value r.repF) := rfl
  have htagF : (T.atlas.raw sign label).tag r.repF = (L.raw sign label).lift := by
    calc (T.atlas.raw sign label).tag r.repF
        = (liftedIndependentJet (T.atlas.raw sign label) [slot]).tag r.repF := rfl
      _ = r.lift := r.coherentF
      _ = Ev.lift := htag
      _ = (L'.raw sign label).lift := hEvlift
      _ = levelLift E sign d := tail_raw_lift L' sign d μ
      _ = (L.raw sign label).lift := (tail_raw_lift L sign d μ).symm
  let rAt : RepresentativeAt (T.atlas.raw sign label) (L.raw sign label).lift
      ((A.test a).input z) := ⟨r.repF, hin.1, htagF⟩
  have htail := (tailRep_jet T L hzL rAt (word ++ [slot])).symm
  have hslot : complexIndependentJet word
      ((liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF)
      ((A.test a).input z) =
      (L.raw sign label).jet (word ++ [slot]) z := by
    rw [hslotFun, happ]
    exact htail
  have hfold := foldJet_eq (derivPiece T slot σ sign label) (derivBandsAt (p := p) ⟨d, μ⟩) r.repG word (by
    dsimp only [mixedRaw, derivFoldAt, derivBandsAt, derivPiece]
    exact hin.2)
  have htagG : (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG = levelLift E sign d := by
    calc (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG
        = r.lift := by
          dsimp only [derivFoldAt, derivBandsAt, derivPiece, mixedRaw]
          exact r.coherentG
      _ = Ev.lift := htag
      _ = (L'.raw sign label).lift := hEvlift
      _ = levelLift E sign d := tail_raw_lift L' sign d μ
  refine ⟨r.repG, ?_, htagG, ?_⟩
  · dsimp only [derivFoldAt, derivBandsAt, derivPiece, mixedRaw]
    exact hin.2
  calc (L'.raw sign label).jet word z
      = Ev.jet word z := hEvjet.symm
    _ = complexIndependentJet word
          ((liftedAdd (liftedIndependentJet (T.atlas.raw sign label) [slot])
            (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label)).value r)
          ((A.test a).input z) := hjetR
    _ = complexIndependentJet word
          ((liftedIndependentJet (T.atlas.raw sign label) [slot]).value r.repF)
          ((A.test a).input z) +
        complexIndependentJet word
          ((mixedRaw T.atlas (symAtlas T.atlas σ) p π sign label).value r.repG)
          ((A.test a).input z) := hsplit
    _ = (L.raw sign label).jet (word ++ [slot]) z +
          foldContrib (derivPiece T slot σ sign label) (derivBandsAt (p := p) ⟨d, μ⟩) r.repG word
            ((A.test a).input z) := by
        -- Leave `mixedRaw` folded: unfolding it makes `r.repG` ill-typed.
        rw [hslot]
        exact congrArg
          (fun t => (L.raw sign label).jet (word ++ [slot]) z + t) hfold

/-- On a live weight the ambient jet is the coordinate times the tail jet. -/
private theorem weightLive_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} (L : TailEvalOn S₁ T.atlas E)
    {sign : Bool} {d : Fin (m + 1)} {q : Fin m} {μ : Space d.val}
    (hql : q.val < d.val) (hU : UnderPrefix p π ⟨d, μ⟩)
    {z : ℂ} (hz : z ∈ L.domain sign ⟨d, μ⟩)
    (r : ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).Representative)
    (htag : ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).tag r =
      (L.raw sign ⟨d, μ⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hx : (A.test a).input z ∈
      ((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).domain r) :
    complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign ⟨d, μ⟩).value r)
        ((A.test a).input z) =
      ((μ ⟨q.val, hql⟩ : ℝ) : ℂ) *
        (L.raw sign ⟨d, μ⟩).jet word z := by
  classical
  let lab : PacketLabel m := ⟨d, μ⟩
  let c : ℂ := ((μ ⟨q.val, hql⟩ : ℝ) : ℂ)
  have hcond : q.val < lab.1.val ∧ UnderPrefix p π lab := ⟨hql, hU⟩
  have hraw0 : (weightFamily T.atlas p π q).raw sign lab =
      liftedMul (liftedConstant Tag (n + k) ((lab.2 ⟨q.val, hcond.1⟩ : ℝ) : ℂ))
        (T.atlas.raw sign lab) := by
    simp only [weightFamily, dite_eq_left hcond]
  have hc : ((lab.2 ⟨q.val, hcond.1⟩ : ℝ) : ℂ) = c := by
    unfold c lab
    rfl
  have hraw : (weightFamily T.atlas p π q).raw sign lab =
      liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab) := by
    rw [← hc]
    exact hraw0
  let r' : (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).Representative :=
    hraw ▸ r
  have hx' : (A.test a).input z ∈
      (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).domain r' :=
    (fn_domain_cast hraw r ((A.test a).input z)).mp hx
  have hjet0 := fn_jet_cast hraw r word ((A.test a).input z)
  have hmul := constMulJet_eq c r' word hx'
  have htag' : (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).tag r' =
      (L.raw sign lab).lift := (fn_tag_cast hraw r).symm.trans htag
  have htagG : (T.atlas.raw sign lab).tag r'.repG = (L.raw sign lab).lift := by
    calc (T.atlas.raw sign lab).tag r'.repG
        = r'.lift := r'.coherentG
      _ = (liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).tag r' := rfl
      _ = (L.raw sign lab).lift := htag'
  have hinG : (A.test a).input z ∈ (T.atlas.raw sign lab).domain r'.repG := hx'.2
  let rAt : RepresentativeAt (T.atlas.raw sign lab) (L.raw sign lab).lift
      ((A.test a).input z) := ⟨r'.repG, hinG, htagG⟩
  have htail := evaluation_jet_at_representative (L.raw sign lab) hz rAt word
  calc complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign lab).value r) ((A.test a).input z)
      = complexIndependentJet word
          ((liftedMul (liftedConstant Tag (n + k) c) (T.atlas.raw sign lab)).value r')
          ((A.test a).input z) := hjet0
    _ = c * complexIndependentJet word ((T.atlas.raw sign lab).value r'.repG)
          ((A.test a).input z) := hmul
    _ = c * (L.raw sign lab).jet word z := congrArg (fun t => c * t) htail.symm

/-- On a live symbol prefix the ambient jet is the symbol evaluation jet. -/
private theorem prefixLive_jet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    (q : Fin m) (hq : p ≤ q) {S₂ : PacketRequest m n k b}
    (Ls : TailEvalOn S₂ (σ q hq).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {ν : Space d.val}
    (hU : UnderPrefix q 0 ⟨d, ν⟩)
    {z : ℂ} (hz : z ∈ Ls.domain sign ⟨d, ν⟩)
    (r : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).Representative)
    (htag : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).tag r =
      (Ls.raw sign ⟨d, ν⟩).lift)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hx : (A.test a).input z ∈
      ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).domain r) :
    complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign ⟨d, ν⟩).value r)
        ((A.test a).input z) =
      (Ls.raw sign ⟨d, ν⟩).jet word z := by
  classical
  let lab : PacketLabel m := ⟨d, ν⟩
  have hsym : symAtlas T.atlas σ q = (σ q hq).atlas := by
    unfold symAtlas
    rw [dite_eq_left hq]
  have hraw : (prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab =
      ((σ q hq).atlas).raw sign lab := by
    simp only [prefixFamily, hsym]
    exact ite_eq_left hU
  let r' : (((σ q hq).atlas).raw sign lab).Representative := hraw ▸ r
  have hx' : (A.test a).input z ∈ (((σ q hq).atlas).raw sign lab).domain r' :=
    (fn_domain_cast hraw r ((A.test a).input z)).mp hx
  have htag' : (((σ q hq).atlas).raw sign lab).tag r' = (Ls.raw sign lab).lift :=
    (fn_tag_cast hraw r).symm.trans htag
  let rAt : RepresentativeAt (((σ q hq).atlas).raw sign lab) (Ls.raw sign lab).lift
      ((A.test a).input z) := ⟨r', hx', htag'⟩
  calc complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).value r)
        ((A.test a).input z)
      = complexIndependentJet word ((((σ q hq).atlas).raw sign lab).value r')
          ((A.test a).input z) := fn_jet_cast hraw r word ((A.test a).input z)
    _ = (Ls.raw sign lab).jet word z :=
        (evaluation_jet_at_representative (Ls.raw sign lab) hz rAt word).symm

/-- A missing weight is the zero function, so every jet vanishes. -/
private theorem weightDead_jet {q : Fin m} {sign : Bool} {lab : PacketLabel m}
    (hdead : ¬ (q.val < lab.1.val ∧ UnderPrefix p π lab))
    (r : ((weightFamily T.atlas p π q).raw sign lab).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word
        (((weightFamily T.atlas p π q).raw sign lab).value r) x = 0 := by
  classical
  have hraw : (weightFamily T.atlas p π q).raw sign lab = liftedConstant Tag (n + k) 0 := by
    simp only [weightFamily, dite_eq_right hdead]
  rw [fn_jet_cast hraw r word x]
  exact complexIndependentJet_zero word x

/-- A missing symbol prefix is the zero function, so every jet vanishes. -/
private theorem prefixDead_jet {q : Fin m} {sign : Bool} {lab : PacketLabel m}
    (hdead : ¬ UnderPrefix q 0 lab)
    (r : ((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word
        (((prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab).value r) x = 0 := by
  classical
  have hraw : (prefixFamily (symAtlas T.atlas σ q) q 0).raw sign lab =
      liftedConstant Tag (n + k) 0 := by
    simp only [prefixFamily, ite_eq_right hdead]
  rw [fn_jet_cast hraw r word x]
  exact complexIndependentJet_zero word x

private theorem map_sum_zero {α : Type} (l : List α) (f : α → ℂ)
    (hf : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hf a List.mem_cons_self,
        ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), zero_add]

private theorem mem_derivBands {j q : Fin m} (hq : q ∈ derivBands (p := p) j) :
    p ≤ q ∧ q.val < j.val := by
  unfold derivBands at hq
  rw [List.mem_filter] at hq
  obtain ⟨hmem, hlt⟩ := hq
  rw [Finset.mem_toList] at hmem
  have hband : p ≤ q := by
    simpa only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  exact ⟨hband, of_decide_eq_true hlt⟩

private theorem derivBands_empty {j : Fin m} (h : j.val ≤ p.val) : derivBands (p := p) j = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hpq, hlt⟩ := mem_derivBands hq
  exact lt_irrefl q.val (lt_of_lt_of_le hlt (le_trans h (Fin.le_def.mp hpq)))

/-- A list of length zero contributes nothing under `flatMap`. The nil rewrite
stays on the list variable, so the mapped function may depend on that list. -/
private theorem flatMap_length_of_length_zero {α β : Type} (l : List α) {f : α → List β}
    (h : l.length = 0) : (List.flatMap f l).length = 0 := by
  have hempty : l = [] := List.eq_nil_of_length_eq_zero h
  subst hempty
  simp [List.flatMap_nil, List.length_nil]

open Classical

/-- Leibniz contribution of one mixed fiber pair. A pair that misses either
prefix contributes nothing. -/
private def pairLeibniz {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩ then
    ((wordSplits word).map fun s =>
      (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          (L.raw sign ⟨j.castSucc, left⟩).jet s.1 z) *
        ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 z).sum
  else 0

/-- Sum of the Leibniz contributions over the raw-product fiber at one band. -/
private def bandJet {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (sign : Bool) (j : Fin m) (α : Space j.val) (q : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if hq : p ≤ q then
    if hql : q.val < j.val then
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign (j.castSucc) α,
        pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z
    else 0
  else 0

/-- Leibniz contribution of one mixed fiber pair at a label. A pair that misses
either prefix contributes nothing. -/
private def pairLeibnizAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {q : Fin m} (hq : p ≤ q) (hql : q.val < d.val)
    (left right : Space d.val) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if UnderPrefix p π ⟨d, left⟩ ∧ UnderPrefix q 0 ⟨d, right⟩ then
    ((wordSplits word).map fun s =>
      (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          (L.raw sign ⟨d, left⟩).jet s.1 z) *
        ((Ls q hq).raw sign ⟨d, right⟩).jet s.2 z).sum
  else 0

/-- Sum of the Leibniz contributions over the raw-product fiber at one band of a
label. -/
private def bandJetAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (sign : Bool) (d : Fin (m + 1)) (μ : Space d.val) (q : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  if hq : p ≤ q then
    if hql : q.val < d.val then
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
        pairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z
    else 0
  else 0

/-- The jet of one mixed raw product is the Leibniz sum on live fiber pairs. -/
private theorem rawProduct_jet_formula {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {q : Fin m}
    (hq : p ≤ q) (hql : q.val < d.val)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (R : RawProductRepresentative (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)
    (hx : (A.test a).input z ∈ R.domain) (hlift : R.lift = levelLift E sign d) :
    complexIndependentJet word
        ((liftedRawProduct (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ).value R)
        ((A.test a).input z) =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
        pairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z := by
  classical
  have hjet := rawProductJet_eq R word hx
  refine hjet.trans (Finset.sum_congr rfl ?_)
  intro idx _
  let x := (A.test a).input z
  let lab : PacketLabel m := ⟨d, μ⟩
  by_cases hboth : UnderPrefix p π ⟨d, idx.val.1⟩ ∧
      UnderPrefix q 0 ⟨d, idx.val.2⟩
  · have hU1 : UnderPrefix p π ⟨d, idx.val.1⟩ := hboth.1
    have hU2 : UnderPrefix q 0 ⟨d, idx.val.2⟩ := hboth.2
    have hmem : idx.val ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign
        d μ := idx.property
    have hdoms := (hL.1 sign lab z hz').2 q hq hql idx.val hmem hU1 hU2
    have htagW : ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).tag
        (R.left idx) = (L.raw sign ⟨d, idx.val.1⟩).lift := by
      calc ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).tag (R.left idx)
          = R.lift := R.left_lift idx
        _ = levelLift E sign d := hlift
        _ = (L.raw sign ⟨d, idx.val.1⟩).lift := (tail_raw_lift L sign d idx.val.1).symm
    have htagP : ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
        ⟨d, idx.val.2⟩).tag (R.right idx) =
        ((Ls q hq).raw sign ⟨d, idx.val.2⟩).lift := by
      calc ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
            ⟨d, idx.val.2⟩).tag (R.right idx)
          = R.lift := R.right_lift idx
        _ = levelLift E sign d := hlift
        _ = ((Ls q hq).raw sign ⟨d, idx.val.2⟩).lift :=
            (tail_raw_lift (Ls q hq) sign d idx.val.2).symm
    have hxW : x ∈ ((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).domain
        (R.left idx) := ((R.mem_domain x).mp hx idx).1
    have hxP : x ∈ ((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
        ⟨d, idx.val.2⟩).domain (R.right idx) := ((R.mem_domain x).mp hx idx).2
    have hmap : (wordSplits word).map (fun s =>
          complexIndependentJet s.1
            (((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).value
              (R.left idx)) x *
          complexIndependentJet s.2
            (((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
              ⟨d, idx.val.2⟩).value (R.right idx)) x) =
        (wordSplits word).map (fun s =>
          (((idx.val.1 ⟨q.val, hql⟩ : ℝ) : ℂ) *
              (L.raw sign ⟨d, idx.val.1⟩).jet s.1 z) *
            ((Ls q hq).raw sign ⟨d, idx.val.2⟩).jet s.2 z) := by
      refine List.map_congr_left ?_
      intro s _
      rw [weightLive_jet T L hql hU1 hdoms.1 (R.left idx) htagW s.1 hxW,
        prefixLive_jet T slot σ q hq (Ls q hq) hU2 hdoms.2 (R.right idx) htagP s.2 hxP]
    rw [hmap]
    exact (ite_eq_left hboth).symm
  · have hdead : (wordSplits word).map (fun s =>
        complexIndependentJet s.1
          (((weightFamily T.atlas p π q).raw sign ⟨d, idx.val.1⟩).value
            (R.left idx)) x *
        complexIndependentJet s.2
          (((prefixFamily ((symAtlas T.atlas σ) q) q 0).raw sign
            ⟨d, idx.val.2⟩).value (R.right idx)) x) =
        (wordSplits word).map (fun _ => (0 : ℂ)) := by
      refine List.map_congr_left ?_
      intro s _
      rcases not_and_or.mp hboth with hdeadL | hdeadR
      · have hnot : ¬ (q.val < (⟨d, idx.val.1⟩ : PacketLabel m).1.val ∧
            UnderPrefix p π ⟨d, idx.val.1⟩) := by
          intro h
          exact hdeadL h.2
        rw [weightDead_jet T hnot (R.left idx) s.1 x, zero_mul]
      · rw [prefixDead_jet T slot σ hdeadR (R.right idx) s.2 x, mul_zero]
    rw [hdead, map_sum_zero (wordSplits word) (fun _ => (0 : ℂ)) (fun _ _ => rfl)]
    exact (ite_eq_right hboth).symm

/-- The mixed fold is the sum of the band jets. -/
private theorem fold_band_sum {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (qs : List (Fin m)) (hqs : ∀ q ∈ qs, p ≤ q ∧ q.val < d.val)
    (r : (qs.foldr (fun q acc => liftedAdd (derivPiece T slot σ sign ⟨d, μ⟩ q) acc)
      (liftedConstant Tag (n + k) 0)).Representative)
    (htag : (qs.foldr (fun q acc => liftedAdd (derivPiece T slot σ sign ⟨d, μ⟩ q) acc)
      (liftedConstant Tag (n + k) 0)).tag r = levelLift E sign d)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hx : (A.test a).input z ∈
      (qs.foldr (fun q acc => liftedAdd (derivPiece T slot σ sign ⟨d, μ⟩ q) acc)
        (liftedConstant Tag (n + k) 0)).domain r) :
    foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) qs r word ((A.test a).input z) =
      (qs.map fun q => bandJetAt T slot σ L Ls sign d μ q word z).sum := by
  classical
  induction qs generalizing z with
  | nil =>
      simp only [foldContrib, List.map_nil, List.sum_nil, liftedConstant]
      exact complexIndependentJet_zero word ((A.test a).input z)
  | cons q qs ih =>
      have hq1 := hqs q List.mem_cons_self
      have htail : ∀ q' ∈ qs, p ≤ q' ∧ q'.val < d.val :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
      have hpiece := rawProduct_jet_formula T slot σ L Ls L' hL hq1.1 hq1.2 word hz'
        r.repF hx.1 (by
          calc r.repF.lift
              = (derivPiece T slot σ sign ⟨d, μ⟩ q).tag r.repF := rfl
            _ = r.lift := r.coherentF
            _ = levelLift E sign d := htag)
      have hrest := ih htail r.repG (by
        calc (qs.foldr (fun q acc => liftedAdd (derivPiece T slot σ sign ⟨d, μ⟩ q) acc)
              (liftedConstant Tag (n + k) 0)).tag r.repG
            = r.lift := r.coherentG
          _ = levelLift E sign d := htag) hz' hx.2
      have hband : bandJetAt T slot σ L Ls sign d μ q word z =
          ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
            pairLeibnizAt T slot σ (sign := sign) L Ls hq1.1 hq1.2 idx.val.1 idx.val.2 word z := by
        unfold bandJetAt
        rw [dite_eq_left hq1.1, dite_eq_left hq1.2]
      have hpiece' : complexIndependentJet word
          ((derivPiece T slot σ sign ⟨d, μ⟩ q).value r.repF)
          ((A.test a).input z) =
          ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
              (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
            pairLeibnizAt T slot σ (sign := sign) L Ls hq1.1 hq1.2 idx.val.1 idx.val.2 word z := by
        simpa only [derivPiece] using hpiece
      have hsplit : foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) (q :: qs) r word
          ((A.test a).input z) =
          complexIndependentJet word
            ((derivPiece T slot σ sign ⟨d, μ⟩ q).value r.repF)
            ((A.test a).input z) +
          foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) qs r.repG word
            ((A.test a).input z) := by
        dsimp only [foldContrib]
      rw [hsplit, hpiece', hrest]
      simp only [List.map_cons, List.sum_cons, hband]

/-- On the derivative domain the jet at any label is the slot jet plus the live
mixed Leibniz sum. -/
private theorem derivJetAt_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      (L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z +
        ((derivBandsAt (p := p) ⟨d, μ⟩).map fun q =>
          bandJetAt T slot σ L Ls sign d μ q word z).sum := by
  classical
  have hLdom : z ∈ L.domain sign ⟨d, μ⟩ :=
    (hL.1 sign ⟨d, μ⟩ z hz').1
  by_cases hlevel : d.val ≤ p.val
  · rw [derivBandsAt_empty hlevel]
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact slotJet_eq T slot σ L L' word hLdom hz' hlevel hreach
  · obtain ⟨r, hx, htag, hfold⟩ := highJet_fold T slot σ L L' word hLdom hz' hlevel hreach
    have hsum := fold_band_sum T slot σ L Ls L' hL (derivBandsAt (p := p) ⟨d, μ⟩)
      (fun q hq => mem_derivBandsAt hq) r htag word hz' hx
    rw [hfold, hsum]

/-- On the derivative domain the jet is the slot jet plus the live mixed Leibniz sum. -/
private theorem derivJet_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α) :
    (L'.raw sign ⟨j.castSucc, α⟩).jet word z =
      (L.raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) z +
        ((derivBands (p := p) j).map fun q => bandJet T slot σ L Ls sign j α q word z).sum :=
  derivJetAt_eq T slot σ L Ls L' hL word hz' hreach

private theorem le_foldr_max {l : List ℝ} {a : ℝ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact le_trans (ih ha) (le_max_right _ _)

private theorem foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldr_cons]
      exact le_trans ih (le_max_right _ _)

private theorem logPlusNorm_add_parts (a b : ℂ) :
    logPlusNorm (a + b) ≤ Real.log 2 + logPlusNorm a + logPlusNorm b := by
  have hmax : max (logPlusNorm a) (logPlusNorm b) ≤ logPlusNorm a + logPlusNorm b := by
    rcases le_total (logPlusNorm a) (logPlusNorm b) with h | h
    · rw [max_eq_right h]
      linarith [logPlusNorm_nonneg a]
    · rw [max_eq_left h]
      linarith [logPlusNorm_nonneg b]
  linarith [logPlusNorm_add_le a b, hmax]

private theorem logPlusNorm_finset_le {ι : Type} (s : Finset ι) (X : ι → ℂ) {B : ℝ}
    (hB : ∀ i ∈ s, logPlusNorm (X i) ≤ B) :
    logPlusNorm (∑ i ∈ s, X i) ≤ (s.card : ℝ) * Real.log 2 + (s.card : ℝ) * B := by
  have hsum : ∑ i ∈ s, logPlusNorm (X i) ≤ (s.card : ℝ) * B := by
    calc ∑ i ∈ s, logPlusNorm (X i) ≤ ∑ i ∈ s, B := Finset.sum_le_sum hB
      _ = (s.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith [logPlusNorm_sum_le s X, hsum]

private theorem logPlusNorm_list_le (l : List ℂ) {B : ℝ} (hB : ∀ a ∈ l, logPlusNorm a ≤ B) :
    logPlusNorm l.sum ≤ (l.length : ℝ) * Real.log 2 + (l.length : ℝ) * B := by
  have hsum : (l.map logPlusNorm).sum ≤ (l.length : ℝ) * B := by
    have hlen : (l.map logPlusNorm).length = l.length := List.length_map logPlusNorm
    have hmem : ∀ a ∈ l.map logPlusNorm, a ≤ B := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hB b hb
    calc (l.map logPlusNorm).sum ≤ (l.map logPlusNorm).length * B :=
          list_sum_le_length_mul _ _ hmem
      _ = (l.length : ℝ) * B := by rw [hlen]
  linarith [logPlusNorm_listSum_le l, hsum]

private theorem absorb_add {A B S E : ℝ} (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E) (hA : 0 ≤ A) :
    A + B * S + B * E ≤ (A + B) * S + (A + B) * E := by
  have hAS : A ≤ A * S := by nlinarith
  nlinarith [mul_nonneg hA hE]

/-- An output label of the derivative request is a label of the tail request. -/
private theorem output_label_tail (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} (hα : (sign, x) ∈ (tailRequested p π R).labels) :
    (sign, x) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  classical
  simp only [tailRequested, Finset.mem_union] at hα ⊢
  rcases hα with hα | hα
  · refine Or.inl ?_
    simp only [derivTailRequest, Finset.mem_union]
    exact Or.inl (Or.inl hα)
  · exact Or.inr hα

/-- The selected common thresholds suffice for the complete domain of the
derivative, including uses on the preceding fringe. Source: 03-separation.tex:91–147
and 04-calculus.tex:95–109,245–313,356–402. -/
private theorem derivative_cover {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} (R : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B
      (fun a => Ls a q h))
    (i : ι) {sign : Bool} {x : PacketLabel m} {z : ℂ}
    (hstart : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hreadyTB : TB.threshold.Ready (A.test i).path z.re)
    (hreadySym : ∀ q (hq : p ≤ q), (TBs q hq).threshold.Ready (A.test i).path z.re)
    (h : (A.test i).MainDemandAt (tailRequested p π R) sign x z) :
    z ∈ (L' i).domain sign x := by
  refine (hD i sign x z).mpr ⟨TB.coverage i sign x z ⟨hstart, hreadyTB⟩
    ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).main h), ?_, ?_⟩
  · intro q hq hl pr hpr hp
    exact TB.coverage i sign _ z ⟨hstart, hreadyTB⟩
      ((deriv_left_occurrence (x := x) (pr := pr) T.atlas (symAtlas T.atlas σ)
        slot R hq hl hpr hp).main h)
  · intro q hq hl pr hpr hp
    exact (TBs q hq).coverage i sign _ z ⟨hstart, hreadySym q hq⟩
      ((deriv_right_occurrence (x := x) (pr := pr) T.atlas (symAtlas T.atlas σ)
        R hq hl hpr hp).main h)

/-- A label strictly above the owning band already belongs to the original request. -/
private theorem high_label_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} (hα : (sign, x) ∈ (tailRequested p π R).labels)
    (hhigh : p.val < x.1.val) : (sign, x) ∈ R.labels := by
  classical
  simp only [tailRequested, Finset.mem_union] at hα
  rcases hα with hα | hroot
  · exact hα
  · exfalso
    have hval : x.1.val = p.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hroot
      rcases hroot with h | h
      · have h1 : x.1 = (⟨p.castSucc, π⟩ : PacketLabel m).1 :=
          congrArg (fun t : Bool × PacketLabel m => t.2.1) h
        exact congrArg (Fin.val : Fin (m + 1) → ℕ) h1
      · have h1 : x.1 = (⟨p.castSucc, π⟩ : PacketLabel m).1 :=
          congrArg (fun t : Bool × PacketLabel m => t.2.1) h
        exact congrArg (Fin.val : Fin (m + 1) → ℕ) h1
    exact lt_irrefl _ (hval ▸ hhigh)

private theorem slot_derivative_mem (R : PacketRequest m n k b)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives) :
    word ++ [slot] ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives := by
  classical
  simp only [derivTailRequest, slotWords, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨word, hw, rfl⟩

private theorem sub_derivative_tail (R : PacketRequest m n k b)
    {word v : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    (hv : List.Sublist v word) :
    v ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives := by
  classical
  simp only [derivTailRequest, slotWords, Finset.mem_union]
  exact Or.inl (R.derivatives_sublist word hw v hv)

private theorem sub_derivative_symbol (R : PacketRequest m n k b) {q : Fin m}
    {word v : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives)
    (hv : List.Sublist v word) :
    v ∈ (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives :=
  R.derivatives_sublist word hw v hv

/-- Derivative sets are unchanged by adding the requested root labels. -/
private theorem tail_derivatives_eq (R : PacketRequest m n k b) :
    (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives =
      (tailRequested p π
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).derivatives := by
  unfold tailRequested
  rfl

private theorem symbol_derivatives_eq (q : Fin m) (R : PacketRequest m n k b) :
    (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives =
      (requestedTailRequest q
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).derivatives := by
  unfold requestedTailRequest
  rfl

/-- A contributing left fiber label is requested of the tail. -/
private theorem fiber_tail_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} {q : Fin m} (hα : (sign, x) ∈ R.labels) (hq : p ≤ q)
    (hql : q.val < x.1.val) (pr : Space x.1.val × Space x.1.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2)
    (hU1 : UnderPrefix p π ⟨x.1, pr.1⟩) (_hU2 : UnderPrefix q 0 ⟨x.1, pr.2⟩) :
    (sign, ⟨x.1, pr.1⟩) ∈
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)).labels := by
  classical
  have hlist : (sign, (⟨x.1, pr.1⟩ : PacketLabel m)) ∈
      derivTailFiberLabels T.atlas (symAtlas T.atlas σ) p π (sign, x) := by
    unfold derivTailFiberLabels
    refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr ?_, decide_eq_true ?_⟩
      · simp only [bandsFrom, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq
      · exact hql
    · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true ?_⟩
      exact hU1
  have hfin : (sign, (⟨x.1, pr.1⟩ : PacketLabel m)) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).labels := by
    simp only [derivTailRequest, Finset.mem_union]
    exact Or.inl (Or.inr (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨(sign, x), Finset.mem_toList.mpr hα, hlist⟩)))
  exact Finset.mem_union_left _ hfin

/-- A contributing right fiber label is requested of the symbol at band `q`. -/
private theorem fiber_symbol_mem (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} {q : Fin m} (hα : (sign, x) ∈ R.labels) (_hq : p ≤ q)
    (hql : q.val < x.1.val) (pr : Space x.1.val × Space x.1.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2)
    (_hU1 : UnderPrefix p π ⟨x.1, pr.1⟩) (hU2 : UnderPrefix q 0 ⟨x.1, pr.2⟩) :
    (sign, ⟨x.1, pr.2⟩) ∈
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)).labels := by
  classical
  have hlist : (sign, (⟨x.1, pr.2⟩ : PacketLabel m)) ∈
      derivSymbolFiberLabels T.atlas (symAtlas T.atlas σ) p π q (sign, x) := by
    unfold derivSymbolFiberLabels
    split_ifs with hlt
    · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, decide_eq_true ?_⟩
      exact hU2
    · exact absurd hql hlt
  have hfin : (sign, (⟨x.1, pr.2⟩ : PacketLabel m)) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).labels := by
    simp only [derivSymbolRequest, Finset.mem_union]
    refine Or.inl ?_
    refine List.mem_toFinset.mpr ?_
    refine List.mem_flatMap.mpr ⟨(sign, x), Finset.mem_toList.mpr hα, hlist⟩
  exact Finset.mem_union_left _ hfin

/-- One fiber coordinate is at most the request's mixed-growth majorant. -/
private theorem coord_abs_le_extra (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} (hα : (sign, x) ∈ tailGrowthLabels R)
    {q : Fin m} (pr : Space x.1.val × Space x.1.val)
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2)
    (i : Fin x.1.val) : |pr.1 i| ≤ derivGrowthExtra T slot σ R := by
  classical
  have hsum : |pr.1 i| ≤ ∑ l : Fin x.1.val, |pr.1 l| :=
    Finset.single_le_sum (f := fun l : Fin x.1.val => |pr.1 l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hpair : ∑ l : Fin x.1.val, |pr.1 l| ≤
      ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2,
        (1 + ∑ l : Fin x.1.val, |t.1 l|) := by
    have hone : ∑ l : Fin x.1.val, |pr.1 l| ≤ 1 + ∑ l : Fin x.1.val, |pr.1 l| := by linarith
    exact hone.trans (Finset.single_le_sum
      (f := fun t : Space x.1.val × Space x.1.val => 1 + ∑ l : Fin x.1.val, |t.1 l|)
      (fun _ _ => by positivity) hpr)
  have hqsum : (∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2,
      (1 + ∑ l : Fin x.1.val, |t.1 l|)) ≤ ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign x.1 x.2,
          (1 + ∑ l : Fin x.1.val, |t.1 l|) :=
    Finset.single_le_sum
      (f := fun r : Fin m =>
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign x.1 x.2,
          (1 + ∑ l : Fin x.1.val, |t.1 l|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      (Finset.mem_univ q)
  have hlab : (∑ r : Fin m, ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign
      x.1 x.2, (1 + ∑ l : Fin x.1.val, |t.1 l|)) ≤
      (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
          (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) := by
    have hterm : (∑ r : Fin m, ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign
        x.1 x.2, (1 + ∑ l : Fin x.1.val, |t.1 l|)) =
        (fun x : Bool × PacketLabel m => ∑ r : Fin m,
          ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
            (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) (sign, x) := by
      rfl
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun x : Bool × PacketLabel m => ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
          (1 + ∑ l : Fin (x.2.1).val, |t.1 l|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by positivity))) hα
  have hextra : (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
      ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
        (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) ≤ derivGrowthExtra T slot σ R := by
    unfold derivGrowthExtra
    have hsame :
        (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
          ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
            (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) =
        ((tailGrowthLabels R).sum fun x => ∑ q : Fin m,
          ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
            (1 + ∑ l, |pr.1 l|)) := by
      rfl
    rw [hsame, add_assoc]
    refine le_add_of_nonneg_right ?_
    have hcast : (0 : ℝ) ≤ ((R.derivatives.sup List.length : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact hsum.trans (hpair.trans (hqsum.trans (hlab.trans hextra)))

private theorem logPlusNorm_of_abs_le {t M : ℝ} (_hM : 0 ≤ M) (ht : |t| ≤ M) :
    logPlusNorm (t : ℂ) ≤ Real.log (max 1 M) := by
  have hpos : (0 : ℝ) < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |t|)
  rw [logPlusNorm, Complex.norm_real]
  exact Real.log_le_log hpos (max_le_max le_rfl ht)

private theorem logPlusNorm_zero_le {B : ℝ} (hB : 0 ≤ B) : logPlusNorm (0 : ℂ) ≤ B := by
  have h0 : logPlusNorm (0 : ℂ) = 0 := by
    rw [logPlusNorm]
    simp [norm_zero, Real.log_one]
  linarith

private theorem logPlusNorm_factor_product {a b c : ℂ} {A B : ℝ}
    (ha : logPlusNorm a ≤ A) (hb : logPlusNorm b ≤ B) (hc : logPlusNorm c ≤ B) :
    logPlusNorm ((a * b) * c) ≤ A + 2 * B := by
  linarith [logPlusNorm_mul_le (a * b) c, logPlusNorm_mul_le a b]

private theorem extra_one_le (R : PacketRequest m n k b) :
    (1 : ℝ) ≤ derivGrowthExtra T slot σ R := by
  unfold derivGrowthExtra
  have hsum : 0 ≤ (tailGrowthLabels R).sum (fun x => ∑ q : Fin m,
      ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
        (1 + ∑ l, |pr.1 l|)) := by
    refine Finset.sum_nonneg ?_
    intro _ _
    refine Finset.sum_nonneg ?_
    intro _ _
    refine Finset.sum_nonneg ?_
    intro pr _
    have habs : 0 ≤ ∑ l, |pr.1 l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hcast : (0 : ℝ) ≤ ((R.derivatives.sup List.length : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

private def splitBudget (R : PacketRequest m n k b) : ℝ :=
  (2 : ℝ) ^ (R.derivatives.sup List.length : ℕ)

private theorem splitBudget_one_le (R : PacketRequest m n k b) : 1 ≤ splitBudget R := by
  unfold splitBudget
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem split_count_le (R : PacketRequest m n k b)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ R.derivatives) :
    ((wordSplits word).length : ℝ) ≤ splitBudget R := by
  have hlen : word.length ≤ R.derivatives.sup List.length :=
    Finset.le_sup (f := List.length) hw
  unfold splitBudget
  rw [wordSplits_card, Nat.cast_pow]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlen

private def lambdaBudget (R : PacketRequest m n k b) : ℝ :=
  Real.log (max (1 : ℝ) (derivGrowthExtra T slot σ R))

private theorem lam_budget_le (R : PacketRequest m n k b) {c : ℂ}
    (h : logPlusNorm c ≤ Real.log (max (1 : ℝ) (derivGrowthExtra T slot σ R))) :
    logPlusNorm c ≤ lambdaBudget T slot σ R := by
  simpa [lambdaBudget] using h

private theorem lambdaBudget_nonneg (R : PacketRequest m n k b) : 0 ≤ lambdaBudget T slot σ R := by
  unfold lambdaBudget
  exact Real.log_nonneg (le_max_left (1 : ℝ) _)

private theorem derivBands_length_nat (j : Fin m) : (derivBands (p := p) j).length ≤ m := by
  unfold derivBands
  refine (List.length_filter_le (fun q : Fin m => decide (q.val < j.val))
    ((bandsFrom p).toList)).trans ?_
  rw [Finset.length_toList]
  simpa only [Fintype.card_fin] using Finset.card_le_univ (bandsFrom p)

private theorem derivBands_length_le (j : Fin m) :
    ((derivBands (p := p) j).length : ℝ) ≤ m :=
  Nat.cast_le.mpr (derivBands_length_nat j)

private theorem fiber_card_le_extra (R : PacketRequest m n k b) {sign : Bool} {x : PacketLabel m} (hα : (sign, x) ∈ tailGrowthLabels R) (q : Fin m) :
    ((mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2).card : ℝ) ≤
      derivGrowthExtra T slot σ R := by
  classical
  have hcard : ((mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2).card : ℝ) ≤
      ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2,
        (1 + ∑ l : Fin x.1.val, |t.1 l|) := by
    calc ((mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2).card : ℝ)
        = ((mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2).card : ℝ) * 1 := by
          ring
      _ = ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2, (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2,
            (1 + ∑ l : Fin x.1.val, |t.1 l|) :=
          Finset.sum_le_sum (fun t _ => by
            have : 0 ≤ ∑ l : Fin x.1.val, |t.1 l| :=
              Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            linarith)
  have hqsum : (∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign x.1 x.2,
      (1 + ∑ l : Fin x.1.val, |t.1 l|)) ≤ ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign x.1 x.2,
          (1 + ∑ l : Fin x.1.val, |t.1 l|) :=
    Finset.single_le_sum
      (f := fun r : Fin m =>
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign x.1 x.2,
          (1 + ∑ l : Fin x.1.val, |t.1 l|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      (Finset.mem_univ q)
  have hlab : (∑ r : Fin m, ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign
      x.1 x.2, (1 + ∑ l : Fin x.1.val, |t.1 l|)) ≤
      (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
          (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) := by
    have hterm : (∑ r : Fin m, ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r sign
        x.1 x.2, (1 + ∑ l : Fin x.1.val, |t.1 l|)) =
        (fun x : Bool × PacketLabel m => ∑ r : Fin m,
          ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
            (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) (sign, x) := by
      rfl
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun x : Bool × PacketLabel m => ∑ r : Fin m,
        ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
          (1 + ∑ l : Fin (x.2.1).val, |t.1 l|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by positivity))) hα
  have hextra : (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
      ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
        (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) ≤ derivGrowthExtra T slot σ R := by
    unfold derivGrowthExtra
    have hsame :
        (tailGrowthLabels R).sum (fun x => ∑ r : Fin m,
          ∑ t ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π r x.1 x.2.1 x.2.2,
            (1 + ∑ l : Fin (x.2.1).val, |t.1 l|)) =
        ((tailGrowthLabels R).sum fun x => ∑ q : Fin m,
          ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
            (1 + ∑ l, |pr.1 l|)) := by
      rfl
    rw [hsame, add_assoc]
    refine le_add_of_nonneg_right ?_
    have hcast : (0 : ℝ) ≤ ((R.derivatives.sup List.length : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact hcard.trans (hqsum.trans (hlab.trans hextra))

/-- Logarithmic size of one Leibniz list, counted by `splitBudget`. -/
private def pairBudget (R : PacketRequest m n k b) (K S E : ℝ) : ℝ :=
  splitBudget R * Real.log 2 +
    splitBudget R * (lambdaBudget T slot σ R + 2 * (K * S + K * E))

/-- Logarithmic size of one mixed band, counted by `derivGrowthExtra`. -/
private def bandBudget (R : PacketRequest m n k b) (K S E : ℝ) : ℝ :=
  derivGrowthExtra T slot σ R * Real.log 2 +
    derivGrowthExtra T slot σ R * pairBudget T slot σ R K S E

/-- Additive part of the derivative-jet logarithm, independent of the factor constant. -/
private def derivLogAdd (R : PacketRequest m n k b) : ℝ :=
  Real.log 2 * (1 + (m : ℝ) + (m : ℝ) * derivGrowthExtra T slot σ R +
      (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R) +
    (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R * lambdaBudget T slot σ R

/-- Coefficient of a factor bound `K * S + K * E` in the derivative-jet logarithm. -/
private def derivLogCoeff (R : PacketRequest m n k b) : ℝ :=
  1 + 2 * (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R

/-- Constant in front of `S` and of the entering term, for factor constant `K`. -/
private def derivLogConstant (R : PacketRequest m n k b) (K : ℝ) : ℝ :=
  derivLogAdd T slot σ R + derivLogCoeff T slot σ R * K

private theorem derivLogAdd_nonneg (R : PacketRequest m n k b) : 0 ≤ derivLogAdd T slot σ R := by
  unfold derivLogAdd lambdaBudget
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hextra : 0 ≤ derivGrowthExtra T slot σ R :=
    le_trans zero_le_one (extra_one_le T slot σ R)
  have hsplit : 0 ≤ splitBudget R := le_trans zero_le_one (splitBudget_one_le R)
  have hLam : 0 ≤ Real.log (max (1 : ℝ) (derivGrowthExtra T slot σ R)) :=
    Real.log_nonneg (le_max_left (1 : ℝ) _)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ (m : ℝ) * derivGrowthExtra T slot σ R := mul_nonneg hm hextra
  have h2 : 0 ≤ (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R := mul_nonneg h1 hsplit
  have h3 : 0 ≤ 1 + (m : ℝ) + (m : ℝ) * derivGrowthExtra T slot σ R +
      (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R := by linarith
  have h4 : 0 ≤ Real.log 2 * (1 + (m : ℝ) + (m : ℝ) * derivGrowthExtra T slot σ R +
      (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R) := mul_nonneg hlog h3
  have h5 : 0 ≤ (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R *
      Real.log (max (1 : ℝ) (derivGrowthExtra T slot σ R)) := mul_nonneg h2 hLam
  linarith

private theorem jet_mid_eq (R : PacketRequest m n k b) (K S E : ℝ) :
    Real.log 2 + (K * S + K * E) +
      ((m : ℝ) * Real.log 2 + (m : ℝ) * bandBudget T slot σ R K S E) =
      derivLogAdd T slot σ R + derivLogCoeff T slot σ R * (K * S + K * E) := by
  unfold bandBudget pairBudget derivLogAdd derivLogCoeff lambdaBudget splitBudget
  ring

/-- One live Leibniz summand is at most the coordinate logarithm plus two factor bounds. -/
private theorem leibniz_term_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (R : PacketRequest m n k b)
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hαR : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels R)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (K S E : ℝ)
    (htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (_hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (_hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (_hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (_hv : List.Sublist v word),
      logPlusNorm ((L.raw sign ⟨d, pr.1⟩).jet v z) ≤ K * S + K * E)
    (hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (_hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (_hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (_hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (_hv : List.Sublist v word),
      logPlusNorm (((Ls q hq).raw sign ⟨d, pr.2⟩).jet v z) ≤ K * S + K * E)
    (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val) (left right : Space d.val)
    (hpr : (left, right) ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
    (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)))
    (hs : s ∈ wordSplits word)
    (hboth : UnderPrefix p π ⟨d, left⟩ ∧ UnderPrefix q 0 ⟨d, right⟩) :
    logPlusNorm ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
        (L.raw sign ⟨d, left⟩).jet s.1 z) *
      ((Ls q hq).raw sign ⟨d, right⟩).jet s.2 z) ≤
      lambdaBudget T slot σ R + 2 * (K * S + K * E) := by
  obtain ⟨hs1, hs2⟩ := wordSplits_sublist word s hs
  have hLam := logPlusNorm_of_abs_le
    (le_trans zero_le_one (extra_one_le T slot σ R))
    (coord_abs_le_extra T slot σ R hαR (left, right) hpr ⟨q.val, hql⟩)
  have hLjet := htail q hq hql (left, right) hpr hboth.1 hboth.2 s.1 hs1
  have hSjet := hsym q hq hql (left, right) hpr hboth.1 hboth.2 s.2 hs2
  have hLam' : logPlusNorm ((left ⟨q.val, hql⟩ : ℝ) : ℂ) ≤ lambdaBudget T slot σ R := by
    rw [lambdaBudget]
    exact hLam
  exact logPlusNorm_factor_product hLam' hLjet hSjet

private theorem leibniz_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (R : PacketRequest m n k b)
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hαR : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels R)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) {z : ℂ}
    (K S E : ℝ) (hK : 0 ≤ K) (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E)
    (htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (_hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (_hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (_hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (_hv : List.Sublist v word),
      logPlusNorm ((L.raw sign ⟨d, pr.1⟩).jet v z) ≤ K * S + K * E)
    (hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (_hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (_hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (_hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (_hv : List.Sublist v word),
      logPlusNorm (((Ls q hq).raw sign ⟨d, pr.2⟩).jet v z) ≤ K * S + K * E)
    (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val) (left right : Space d.val)
    (hpr : (left, right) ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ) :
    logPlusNorm (pairLeibnizAt T slot σ (sign := sign) L Ls hq hql left right word z) ≤
      pairBudget T slot σ R K S E := by
  classical
  have hB0 : 0 ≤ K * S + K * E := by nlinarith
  have hinner : 0 ≤ lambdaBudget T slot σ R + 2 * (K * S + K * E) := by
    linarith [lambdaBudget_nonneg T slot σ R]
  have hpairnn : 0 ≤ pairBudget T slot σ R K S E := by
    unfold pairBudget
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hNs : 0 ≤ splitBudget R := le_trans zero_le_one (splitBudget_one_le R)
    nlinarith [mul_nonneg hNs hlog, mul_nonneg hNs hinner]
  by_cases hboth : UnderPrefix p π ⟨d, left⟩ ∧ UnderPrefix q 0 ⟨d, right⟩
  · have hval : pairLeibnizAt T slot σ (sign := sign) L Ls hq hql left right word z =
        ((wordSplits word).map fun s =>
          (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
              (L.raw sign ⟨d, left⟩).jet s.1 z) *
            ((Ls q hq).raw sign ⟨d, right⟩).jet s.2 z).sum := by
      unfold pairLeibnizAt
      exact ite_eq_left hboth
    rw [hval]
    refine (logPlusNorm_list_le (B := lambdaBudget T slot σ R + 2 * (K * S + K * E)) _ ?_).trans ?_
    · intro w hw
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
      exact leibniz_term_log_le T slot σ R L Ls hαR word K S E htail hsym q hq hql
        left right hpr s hs hboth
    simp only [List.length_map]
    have hcount := split_count_le R hword
    have hunit : 0 ≤ Real.log 2 + (lambdaBudget T slot σ R + 2 * (K * S + K * E)) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hscale : ((wordSplits word).length : ℝ) *
          (Real.log 2 + (lambdaBudget T slot σ R + 2 * (K * S + K * E))) ≤
        splitBudget R * (Real.log 2 + (lambdaBudget T slot σ R + 2 * (K * S + K * E))) :=
      mul_le_mul_of_nonneg_right hcount hunit
    have hregroup : ((wordSplits word).length : ℝ) * Real.log 2 +
          ((wordSplits word).length : ℝ) * (lambdaBudget T slot σ R + 2 * (K * S + K * E)) =
        ((wordSplits word).length : ℝ) *
          (Real.log 2 + (lambdaBudget T slot σ R + 2 * (K * S + K * E))) := by ring
    have hregroup' : splitBudget R * Real.log 2 +
          splitBudget R * (lambdaBudget T slot σ R + 2 * (K * S + K * E)) =
        splitBudget R * (Real.log 2 + (lambdaBudget T slot σ R + 2 * (K * S + K * E))) := by ring
    rw [pairBudget, hregroup']
    exact hregroup.symm ▸ hscale
  · have hval : pairLeibnizAt T slot σ (sign := sign) L Ls hq hql left right word z = 0 := by
      unfold pairLeibnizAt
      exact ite_eq_right hboth
    rw [hval]
    exact logPlusNorm_zero_le hpairnn

private theorem band_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (R : PacketRequest m n k b)
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨d, μ⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) {z : ℂ}
    (K S E : ℝ) (hK : 0 ≤ K) (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E)
    (htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((L.raw sign ⟨d, pr.1⟩).jet v z) ≤ K * S + K * E)
    (hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((Ls q hq).raw sign ⟨d, pr.2⟩).jet v z) ≤ K * S + K * E)
    (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val) :
    logPlusNorm (bandJetAt T slot σ L Ls sign d μ q word z) ≤ bandBudget T slot σ R K S E := by
  classical
  have hhigh : p.val < d.val := lt_of_le_of_lt (Fin.le_def.mp hq) hql
  have hαR : (sign, ⟨d, μ⟩) ∈ tailGrowthLabels R :=
    mem_tailGrowthLabels ((deriv_above_root hhigh).requested hα)
  have hband : bandJetAt T slot σ L Ls sign d μ q word z =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ,
        pairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z := by
    unfold bandJetAt
    rw [dite_eq_left hq, dite_eq_left hql]
  rw [hband]
  have hterms : ∀ idx ∈ (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)),
      logPlusNorm (pairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z) ≤
        pairBudget T slot σ R K S E := by
    intro idx _
    exact leibniz_log_le T slot σ R L Ls hαR word hword K S E hK hS hE htail hsym q hq hql
      idx.val.1 idx.val.2 idx.property
  have hsum := logPlusNorm_finset_le
    (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ))
    (fun idx => pairLeibnizAt T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word z)
    hterms
  have hcard : ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)).card : ℝ) ≤
      derivGrowthExtra T slot σ R := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact fiber_card_le_extra T slot σ R hαR q
  have hunit : 0 ≤ Real.log 2 + pairBudget T slot σ R K S E := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hP : 0 ≤ pairBudget T slot σ R K S E := by
      unfold pairBudget
      have hNs : 0 ≤ splitBudget R := le_trans zero_le_one (splitBudget_one_le R)
      have hinner : 0 ≤ lambdaBudget T slot σ R + 2 * (K * S + K * E) := by
        have hB0 : 0 ≤ K * S + K * E := by nlinarith
        linarith [lambdaBudget_nonneg T slot σ R]
      nlinarith [mul_nonneg hNs hlog, mul_nonneg hNs hinner]
    linarith
  have hscale : ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)).card : ℝ) *
        (Real.log 2 + pairBudget T slot σ R K S E) ≤
      derivGrowthExtra T slot σ R * (Real.log 2 + pairBudget T slot σ R K S E) :=
    mul_le_mul_of_nonneg_right hcard hunit
  have hregroup : ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)).card : ℝ) * Real.log 2 +
        ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)).card : ℝ) *
          pairBudget T slot σ R K S E =
      ((Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign d μ)).card : ℝ) *
        (Real.log 2 + pairBudget T slot σ R K S E) := by ring
  rw [bandBudget]
  have hright : derivGrowthExtra T slot σ R * Real.log 2 +
        derivGrowthExtra T slot σ R * pairBudget T slot σ R K S E =
      derivGrowthExtra T slot σ R * (Real.log 2 + pairBudget T slot σ R K S E) := by ring
  rw [hright]
  exact hsum.trans (hregroup.symm ▸ hscale)

/-- A constant zero function has zero independent jets at every representative. -/
private theorem const_zero_jet {d : ℕ} {g : LiftedFunction Tag d}
    (hg : g = liftedConstant Tag d 0) (r : g.Representative)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (g.value r) x = 0 := by
  subst hg
  exact complexIndependentJet_zero word x

/-- A sum with a zero constant summand has, at each point of its domain, the same jet as
the other summand at a representative of that summand. -/
private theorem addZero_jet_rep {d : ℕ} {g M : LiftedFunction Tag d}
    (hg : g = liftedAdd (liftedConstant Tag d 0) M) (r : g.Representative)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ g.domain r) :
    ∃ rM : M.Representative, x ∈ M.domain rM ∧ g.tag r = M.tag rM ∧
      complexIndependentJet word (g.value r) x = complexIndependentJet word (M.value rM) x := by
  subst hg
  refine ⟨r.repG, hx.2, r.coherentG.symm, ?_⟩
  rw [addJet_eq r word hx]
  have h0 : complexIndependentJet word ((liftedConstant Tag d 0).value r.repF) x = 0 :=
    complexIndependentJet_zero word x
  rw [h0, zero_add]

/-- On an unreachable label the slot term vanishes, so the derivative jet is the mixed band
sum alone. The representative comes from the local representation of the derivative
evaluation. -/
private theorem derivJet_unreach_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hunreach : ¬ reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      ((derivBandsAt (p := p) ⟨d, μ⟩).map fun q =>
        bandJetAt T slot σ L Ls sign d μ q word z).sum := by
  classical
  obtain ⟨W₀, r, _, hzW, htag, hloc⟩ := (L'.raw sign ⟨d, μ⟩).locally_represented z hz'
  obtain ⟨hx, hjet⟩ := hloc z ⟨hzW, hz'⟩
  rw [hjet word]
  by_cases hlevel : d.val ≤ p.val
  · have hg : (derivAtlas T slot σ).raw sign ⟨d, μ⟩ = liftedConstant Tag (n + k) 0 := by
      rw [(derivAtlas_spec T slot σ).2.2.2 sign ⟨d, μ⟩]
      unfold derivRaw
      rw [if_pos hlevel]
      unfold derivSlotTerm
      rw [if_neg hunreach]
    rw [derivBandsAt_empty (p := p) (x := ⟨d, μ⟩) hlevel, List.map_nil, List.sum_nil]
    exact const_zero_jet hg r word _
  · have hg : (derivAtlas T slot σ).raw sign ⟨d, μ⟩ =
        liftedAdd (liftedConstant Tag (n + k) 0)
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ⟨d, μ⟩) := by
      rw [(derivAtlas_spec T slot σ).2.2.2 sign ⟨d, μ⟩]
      unfold derivRaw
      rw [if_neg hlevel]
      unfold derivSlotTerm
      rw [if_neg hunreach]
    obtain ⟨rM, hxM, htagM, hjetM⟩ := addZero_jet_rep hg r word hx
    have htagM' := htagM.symm.trans (htag.trans (tail_raw_lift L' sign d μ))
    have hfold := foldJet_eq (derivPiece T slot σ sign ⟨d, μ⟩)
      (derivBandsAt (p := p) ⟨d, μ⟩) rM word hxM
    have hsum := fold_band_sum T slot σ L Ls L' hL (derivBandsAt (p := p) ⟨d, μ⟩)
      (fun q hq => mem_derivBandsAt hq) rM htagM' word hz' hxM
    rw [hjetM]
    exact hfold.trans hsum

/-- Logarithmic bound of a jet that splits into a slot part and a mixed band sum. -/
private theorem derivJet_assemble (R : PacketRequest m n k b) (X Y : ℂ) (K S E : ℝ)
    (hK : 0 ≤ K) (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E)
    (hX : logPlusNorm X ≤ K * S + K * E)
    (hY : logPlusNorm Y ≤ (m : ℝ) * Real.log 2 + (m : ℝ) * bandBudget T slot σ R K S E) :
    logPlusNorm (X + Y) ≤
      derivLogConstant T slot σ R K * S + derivLogConstant T slot σ R K * E := by
  have hsum := logPlusNorm_add_parts X Y
  have hmid : logPlusNorm (X + Y) ≤ Real.log 2 + (K * S + K * E) +
      ((m : ℝ) * Real.log 2 + (m : ℝ) * bandBudget T slot σ R K S E) := by
    linarith
  have hA0 : 0 ≤ derivLogAdd T slot σ R := derivLogAdd_nonneg T slot σ R
  have hrew : derivLogCoeff T slot σ R * (K * S + K * E) =
      (derivLogCoeff T slot σ R * K) * S + (derivLogCoeff T slot σ R * K) * E := by ring
  have hconst : derivLogAdd T slot σ R + derivLogCoeff T slot σ R * (K * S + K * E) ≤
      derivLogConstant T slot σ R K * S + derivLogConstant T slot σ R K * E := by
    rw [derivLogConstant, hrew, ← add_assoc]
    exact absorb_add hS hE hA0
  exact hmid.trans ((jet_mid_eq T slot σ R K S E).le.trans hconst)

/-- Logarithmic size of a derivative jet, once every live factor jet is at most `K * S + K * E`. -/
private theorem derivJet_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (R : PacketRequest m n k b)
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hα : (tailRequested p π R).RequestedMainLabel sign ⟨d, μ⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (K S E : ℝ) (hK : 0 ≤ K) (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E)
    (hslot : logPlusNorm ((L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z) ≤ K * S + K * E)
    (htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((L.raw sign ⟨d, pr.1⟩).jet v z) ≤ K * S + K * E)
    (hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((Ls q hq).raw sign ⟨d, pr.2⟩).jet v z) ≤ K * S + K * E) :
    logPlusNorm ((L'.raw sign ⟨d, μ⟩).jet word z) ≤
      derivLogConstant T slot σ R K * S + derivLogConstant T slot σ R K * E := by
  classical
  have hmixed : logPlusNorm
      (((derivBandsAt (p := p) ⟨d, μ⟩).map fun q => bandJetAt T slot σ L Ls sign d μ q word z).sum) ≤
      (m : ℝ) * Real.log 2 + (m : ℝ) * bandBudget T slot σ R K S E := by
    have hlist := logPlusNorm_list_le
      ((derivBandsAt (p := p) ⟨d, μ⟩).map fun q => bandJetAt T slot σ L Ls sign d μ q word z)
      (by
        intro w hw
        obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hpq, hlt⟩ := mem_derivBandsAt hqmem
        exact band_log_le T slot σ R L Ls hα word hword K S E hK hS hE htail hsym q hpq hlt)
    have hlenmap : ((derivBandsAt (p := p) ⟨d, μ⟩).map
        (fun q => bandJetAt T slot σ L Ls sign d μ q word z)).length =
        (derivBandsAt (p := p) ⟨d, μ⟩).length :=
      List.length_map (fun q => bandJetAt T slot σ L Ls sign d μ q word z)
    rw [hlenmap] at hlist
    have hlen := derivBandsAt_length_le (p := p) ⟨d, μ⟩
    have hunit : 0 ≤ Real.log 2 + bandBudget T slot σ R K S E := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      have hB : 0 ≤ bandBudget T slot σ R K S E := by
        unfold bandBudget pairBudget
        have hextra : 0 ≤ derivGrowthExtra T slot σ R :=
          le_trans zero_le_one (extra_one_le T slot σ R)
        have hNs : 0 ≤ splitBudget R := le_trans zero_le_one (splitBudget_one_le R)
        have hinner : 0 ≤ lambdaBudget T slot σ R + 2 * (K * S + K * E) := by
          have hB0 : 0 ≤ K * S + K * E := by nlinarith
          linarith [lambdaBudget_nonneg T slot σ R]
        have hP : 0 ≤ splitBudget R * Real.log 2 +
            splitBudget R * (lambdaBudget T slot σ R + 2 * (K * S + K * E)) := by
          nlinarith [mul_nonneg hNs hlog, mul_nonneg hNs hinner]
        nlinarith [mul_nonneg hextra hlog, mul_nonneg hextra hP]
      linarith
    have hscale : ((derivBandsAt (p := p) ⟨d, μ⟩).length : ℝ) *
          (Real.log 2 + bandBudget T slot σ R K S E) ≤
        (m : ℝ) * (Real.log 2 + bandBudget T slot σ R K S E) :=
      mul_le_mul_of_nonneg_right hlen hunit
    have hregroup : ((derivBandsAt (p := p) ⟨d, μ⟩).length : ℝ) * Real.log 2 +
          ((derivBandsAt (p := p) ⟨d, μ⟩).length : ℝ) * bandBudget T slot σ R K S E =
        ((derivBandsAt (p := p) ⟨d, μ⟩).length : ℝ) *
          (Real.log 2 + bandBudget T slot σ R K S E) := by ring
    have hright : (m : ℝ) * Real.log 2 + (m : ℝ) * bandBudget T slot σ R K S E =
        (m : ℝ) * (Real.log 2 + bandBudget T slot σ R K S E) := by ring
    rw [hright]
    exact hlist.trans (hregroup.symm ▸ hscale)
  by_cases hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp d.isLt) μ
  · rw [derivJetAt_eq T slot σ L Ls L' hL word hz' hreach]
    exact derivJet_assemble T slot σ R _ _ K S E hK hS hE hslot hmixed
  · rw [derivJet_unreach_eq T slot σ L Ls L' hL word hz' hreach]
    have h0 : logPlusNorm (0 : ℂ) ≤ K * S + K * E :=
      logPlusNorm_zero_le (add_nonneg (mul_nonneg hK (zero_le_one.trans hS)) (mul_nonneg hK hE))
    have hfin := derivJet_assemble T slot σ R (0 : ℂ) _ K S E hK hS hE h0 hmixed
    rwa [zero_add] at hfin

/-- Sum of the symbol-tail constants at bands at or above the owning band. -/
private def symbolConstant (c : ∀ q : Fin m, p ≤ q → ℝ) : ℝ :=
  ∑ q : Fin m, if h : p ≤ q then c q h else 0

private theorem symbolConstant_nonneg {c : ∀ q : Fin m, p ≤ q → ℝ}
    (hc : ∀ q (h : p ≤ q), 0 ≤ c q h) : 0 ≤ symbolConstant c := by
  unfold symbolConstant
  refine Finset.sum_nonneg ?_
  intro q _
  by_cases h : p ≤ q
  · rw [dite_eq_left h]
    exact hc q h
  · rw [dite_eq_right h]

private theorem symbolConstant_le {c : ∀ q : Fin m, p ≤ q → ℝ}
    (hc : ∀ q (h : p ≤ q), 0 ≤ c q h) (q : Fin m) (hq : p ≤ q) :
    c q hq ≤ symbolConstant c := by
  unfold symbolConstant
  have hnn : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (if h : p ≤ r then c r h else (0 : ℝ)) := by
    intro r _
    by_cases hr : p ≤ r
    · rw [dite_eq_left hr]
      exact hc r hr
    · rw [dite_eq_right hr]
  have hsingle := Finset.single_le_sum
    (f := fun r : Fin m => if h : p ≤ r then c r h else (0 : ℝ)) hnn (Finset.mem_univ q)
  rw [dite_eq_left hq] at hsingle
  exact hsingle

private theorem scaled_pair_le {K₀ K S Ent : ℝ} (hK : K₀ ≤ K) (hS : 0 ≤ S) (hE : 0 ≤ Ent) :
    K₀ * S + K₀ * Ent ≤ K * S + K * Ent := by
  have h1 : K₀ * S ≤ K * S := mul_le_mul_of_nonneg_right hK hS
  have h2 : K₀ * Ent ≤ K * Ent := mul_le_mul_of_nonneg_right hK hE
  linarith

private theorem scale_only_le {z : ℂ} {K₀ K S : ℝ}
    (hbound : logPlusNorm z ≤ K₀ * S) (hK : K₀ ≤ K) (hS : 0 ≤ S) :
    logPlusNorm z ≤ K * S + K * (0 : ℝ) := by
  rw [mul_zero, add_zero]
  exact hbound.trans (mul_le_mul_of_nonneg_right hK hS)

/-- Below the side, the derivative jet is at most the absorbed tail-and-symbol constant. -/
private theorem output_below_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} (R : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B
      (fun a => Ls a q h))
    (i : ι) {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hα : (A.test i).MainDemandAt (tailRequested p π R) sign ⟨j.castSucc, α⟩ z)
    (hdom : z ∈ (L' i).domain sign ⟨j.castSucc, α⟩)
    (hstart : (A.test i).workingAnchor - R.backstep < z.re)
    (hreadyTB : TB.threshold.Ready (A.test i).path z.re)
    (hreadySym : ∀ q (hq : p ≤ q), (TBs q hq).threshold.Ready (A.test i).path z.re)
    (hscale : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re) :
    logPlusNorm (((L' i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      derivLogConstant T slot σ R
          (TB.constant + symbolConstant (fun q h => (TBs q h).constant)) *
        (((A.test i).geometry.determination sign j).scale j z).re +
      derivLogConstant T slot σ R
          (TB.constant + symbolConstant (fun q h => (TBs q h).constant)) *
        (A.test i).path.enteringExceptional j := by
  set S : ℝ := (((A.test i).geometry.determination sign j).scale j z).re
  set Ent : ℝ := (A.test i).path.enteringExceptional j
  set c : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).constant
  set K : ℝ := TB.constant + symbolConstant c
  have hc : ∀ q (h : p ≤ q), 0 ≤ c q h := fun q h => (TBs q h).constant_positive.le
  have hsym0 : 0 ≤ symbolConstant c := symbolConstant_nonneg hc
  have hK : 0 ≤ K := by linarith [TB.constant_positive.le]
  have htailK : TB.constant ≤ K := le_add_of_nonneg_right hsym0
  have hEnt : 0 ≤ Ent := enteringExceptional_nonneg (A.test i).path j
  have hS0 : 0 ≤ S := le_trans zero_le_one hscale
  have hzT := (A.test i).mem_ownerRegion_onTail (L i).room sign j .band hstart hz
  have useT := (A.test i).mainDemandAt_onTail (L i).room (side := sign) (j := j)
    (L := tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
    (sign := sign) (α := ⟨j.castSucc, α⟩) hzT.1
  have hslot : logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) z) ≤
      K * S + K * Ent := by
    have hgrow := TB.growth i sign j α
      (word ++ [slot]) (slot_derivative_mem T slot σ R hword) z
      ⟨⟨hzT, hstart.le, hreadyTB⟩, useT ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).main hα)⟩
    exact hgrow.trans (scaled_pair_le htailK hS0 hEnt)
  have htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < j.val)
      (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (j.castSucc) α)
      (hU1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((L i).raw sign ⟨j.castSucc, pr.1⟩).jet v z) ≤ K * S + K * Ent := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hgrow := TB.growth i sign j pr.1 v
      (sub_derivative_tail T slot σ R hword hv) z
      ⟨⟨hzT, hstart.le, hreadyTB⟩,
        (A.test i).mainDemandAt_onTail (L i).room (side := sign) (j := j) hzT.1
        ((deriv_left_occurrence (x := ⟨j.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) slot R hq hql hpr hU1).main hα)⟩
    exact hgrow.trans (scaled_pair_le htailK hS0 hEnt)
  have hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < j.val)
      (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (j.castSucc) α)
      (hU1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((((Ls i q hq).raw sign ⟨j.castSucc, pr.2⟩).jet v z)) ≤
        K * S + K * Ent := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hsymK : c q hq ≤ K :=
      (symbolConstant_le hc q hq).trans (le_add_of_nonneg_left TB.constant_positive.le)
    have hgrow := (TBs q hq).growth i sign j pr.2 v
      (sub_derivative_symbol (q := q) T slot σ R hword hv) z
      ⟨⟨hzT, hstart.le, hreadySym q hq⟩,
        (A.test i).mainDemandAt_onTail (Ls i q hq).room (side := sign) (j := j) hzT.1
        ((deriv_right_occurrence (x := ⟨j.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) R hq hql hpr hU2).main hα)⟩
    exact hgrow.trans (scaled_pair_le hsymK hS0 hEnt)
  exact derivJet_log_le T slot σ R (L i) (fun q hq => Ls i q hq) (L' i) (hL i)
    hα.requestedMainLabel word hword hdom K S Ent hK hscale hEnt hslot htail hsym

/-- The fringe and the simultaneous column both give the scale bound
without the entering term. Apply it to each subword of each live
factor. Source: 03-separation.tex:149–172 and 04-calculus.tex:356–402. -/
private theorem output_scale_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} (R : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B
      (fun a => Ls a q h))
    (i : ι) {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) {z : ℂ}
    (hα : (A.test i).MainDemandAt (tailRequested p π R) sign ⟨j.castSucc, α⟩ z)
    (hdom : z ∈ (L' i).domain sign ⟨j.castSucc, α⟩)
    (atT : ∀ (β : Space j.val) v, v ∈
        (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R).derivatives →
      (A.test i).MainDemandAt
        (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((L i).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
        TB.constant * (((A.test i).geometry.determination sign j).scale j z).re)
    (atS : ∀ q (hq : p ≤ q) (β : Space j.val) v, v ∈
        (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R).derivatives →
      (A.test i).MainDemandAt
        (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((Ls i q hq).raw sign ⟨j.castSucc, β⟩).jet v z) ≤
        (TBs q hq).constant * (((A.test i).geometry.determination sign j).scale j z).re)
    (hscale : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re) :
    logPlusNorm (((L' i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      derivLogConstant T slot σ R
          (TB.constant + symbolConstant (fun q h => (TBs q h).constant)) *
        (((A.test i).geometry.determination sign j).scale j z).re := by
  set S : ℝ := (((A.test i).geometry.determination sign j).scale j z).re
  set c : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).constant
  set K : ℝ := TB.constant + symbolConstant c
  have hc : ∀ q (h : p ≤ q), 0 ≤ c q h := fun q h => (TBs q h).constant_positive.le
  have hsym0 : 0 ≤ symbolConstant c := symbolConstant_nonneg hc
  have hK : 0 ≤ K := by linarith [TB.constant_positive.le]
  have htailK : TB.constant ≤ K := le_add_of_nonneg_right hsym0
  have hS0 : 0 ≤ S := le_trans zero_le_one hscale
  have hslot : logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) z) ≤
      K * S + K * (0 : ℝ) := by
    have hgrow := atT α
      (word ++ [slot]) (slot_derivative_mem T slot σ R hword)
      ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).main hα)
    exact scale_only_le hgrow htailK hS0
  have htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < j.val)
      (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (j.castSucc) α)
      (hU1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((L i).raw sign ⟨j.castSucc, pr.1⟩).jet v z) ≤ K * S + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hgrow := atT pr.1 v
      (sub_derivative_tail T slot σ R hword hv)
      ((deriv_left_occurrence (x := ⟨j.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) slot R hq hql hpr hU1).main hα)
    exact scale_only_le hgrow htailK hS0
  have hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < j.val)
      (pr : Space j.val × Space j.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (j.castSucc) α)
      (hU1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((((Ls i q hq).raw sign ⟨j.castSucc, pr.2⟩).jet v z)) ≤
        K * S + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hsymK : c q hq ≤ K :=
      (symbolConstant_le hc q hq).trans (le_add_of_nonneg_left TB.constant_positive.le)
    have hgrow := atS q hq pr.2 v
      (sub_derivative_symbol (q := q) T slot σ R hword hv)
      ((deriv_right_occurrence (x := ⟨j.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) R hq hql hpr hU2).main hα)
    exact scale_only_le hgrow hsymK hS0
  have hjet := derivJet_log_le T slot σ R (L i) (fun q hq => Ls i q hq) (L' i) (hL i)
    hα.requestedMainLabel word hword hdom K S (0 : ℝ) hK hscale le_rfl hslot htail hsym
  simpa [mul_zero, add_zero] using hjet

/-- Numerical floor that forces the retained buffer to have real part at least one. -/
private def bufferFloor (B : ℕ) : ℝ :=
  ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ B

/-- Symbol-tail comparisons at bands at or above the owning band. -/
private def symbolComparisons
    (cs : ∀ q : Fin m, p ≤ q → List (RateExpression m × ℝ)) :
    List (RateExpression m × ℝ) :=
  (List.ofFn (fun q : Fin m => if h : p ≤ q then cs q h else [])).flatten

private theorem symbolComparisons_mem
    {cs : ∀ q : Fin m, p ≤ q → List (RateExpression m × ℝ)}
    {q : Fin m} (hq : p ≤ q) {e : RateExpression m × ℝ} (he : e ∈ cs q hq) :
    e ∈ symbolComparisons cs := by
  unfold symbolComparisons
  refine List.mem_flatten.mpr ⟨cs q hq, ?_, he⟩
  refine List.mem_ofFn.mpr ⟨q, ?_⟩
  rw [dite_eq_left hq]

private theorem symbolComparisons_expressions
    {cs : ∀ q : Fin m, p ≤ q → List (RateExpression m × ℝ)}
    {e : RateExpression m × ℝ} (he : e ∈ symbolComparisons cs) :
    ∃ q, ∃ hq : p ≤ q, e ∈ cs q hq := by
  unfold symbolComparisons at he
  obtain ⟨l, hl, he⟩ := List.mem_flatten.mp he
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hl
  by_cases hq : p ≤ q
  · rw [dite_eq_left hq] at he
    exact ⟨q, hq, he⟩
  · rw [dite_eq_right hq] at he
    exact (List.not_mem_nil he).elim

/-- Tail comparisons, symbol comparisons, packet comparisons, one buffer floor per band,
and the loss-modulus comparisons. -/
private def outputComparisons (tail sym packet : List (RateExpression m × ℝ)) (B : ℕ)
    (loss : List (RateExpression m × ℝ)) : List (RateExpression m × ℝ) :=
  (((tail ++ sym) ++ packet) ++
    List.ofFn (fun j : Fin m => (RateExpression.logarithm j, bufferFloor B))) ++ loss

private theorem outputComparisons_tail
    {tail sym packet loss : List (RateExpression m × ℝ)} {B : ℕ} {e : RateExpression m × ℝ}
    (he : e ∈ tail) : e ∈ outputComparisons tail sym packet B loss :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ he)))

private theorem outputComparisons_sym
    {tail sym packet loss : List (RateExpression m × ℝ)} {B : ℕ} {e : RateExpression m × ℝ}
    (he : e ∈ sym) : e ∈ outputComparisons tail sym packet B loss :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ he)))

private theorem outputComparisons_packet
    {tail sym packet loss : List (RateExpression m × ℝ)} {B : ℕ} {e : RateExpression m × ℝ}
    (he : e ∈ packet) : e ∈ outputComparisons tail sym packet B loss :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))

private theorem outputComparisons_floor
    (tail sym packet : List (RateExpression m × ℝ)) (B : ℕ) (j : Fin m)
    {loss : List (RateExpression m × ℝ)} :
    (RateExpression.logarithm j, bufferFloor B) ∈ outputComparisons tail sym packet B loss :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

private theorem outputComparisons_loss
    {tail sym packet loss : List (RateExpression m × ℝ)} {B : ℕ} {e : RateExpression m × ℝ}
    (he : e ∈ loss) : e ∈ outputComparisons tail sym packet B loss :=
  List.mem_append_right _ he

private theorem scale_of_floor {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {G : AngularGeometry P} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) {B : ℕ} (hB : G.bufferPower ≤ B)
    {H : RateThreshold m}
    (hmem : (RateExpression.logarithm j, bufferFloor B) ∈ H.comparisons)
    (hr : H.Ready P z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hcmp : bufferFloor B ≤ (RateExpression.logarithm j).eval P z.re := hr _ hmem
  rw [RateExpression.eval, bufferFloor] at hcmp
  exact scale_re_ge_one G hz hB hcmp

private theorem derivLogCoeff_nonneg (R : PacketRequest m n k b) :
    0 ≤ derivLogCoeff T slot σ R := by
  unfold derivLogCoeff
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hextra : 0 ≤ derivGrowthExtra T slot σ R :=
    le_trans zero_le_one (extra_one_le T slot σ R)
  have hsplit : 0 ≤ splitBudget R := le_trans zero_le_one (splitBudget_one_le R)
  have hprod : 0 ≤ 2 * (m : ℝ) * derivGrowthExtra T slot σ R * splitBudget R :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm) hextra) hsplit
  linarith

private theorem le_loss_envelope {x a b M A B : ℝ} (hM : 0 ≤ M) (ha : a ≤ A) (hb : b ≤ B)
    (hx : x ≤ a * M + b) : x ≤ A * M + B := by
  have hmul : a * M ≤ A * M := mul_le_mul_of_nonneg_right ha hM
  linarith

/-- A loss-controlled point has a nonnegative numerical budget: the current scale
of its room is one of the controlled factors. -/
private theorem loss_modulus_nonneg {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} {eta c : ℝ} (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hctrl : B.LossControlledAt eta c i sign j z U) :
    0 ≤ eta * U + c := by
  have hscale := hctrl.2 sign j j (le_refl j) hz
  exact (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans hscale

/-- A later-band join control has a nonnegative numerical budget: the label's own scale
is one of the controlled factors. -/
private theorem join_modulus_nonneg {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {eta c : ℝ} (i : ι) (j : Fin m) (z : ℂ)
    (hjoin : JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c))
    {sign : Bool} {l : Fin m} (hl : j < l)
    (hz : z ∈ ((A.test i).geometry.room sign l).domain) :
    0 ≤ eta * (A.test i).path.joinCost j z.re + c := by
  have hscale := hjoin.2.2.2 sign l l hl (le_refl l) hz
  exact (add_nonneg (abs_nonneg _) (logPlusNorm_nonneg _)).trans hscale

/-- On a band label the derivative jet obeys the summed loss bound. -/
private theorem output_loss_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} (R : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B
      (fun a => Ls a q h))
    (num : ∀ q hq, Hilbert16.IndependentDerivatives.SymbolPointwiseBounds B (TBs q hq))
    (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hctrl : B.LossControlledAt eta c i sign j z U)
    {sign' : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (hα : (A.test i).MainLossDemandAt (tailRequested p π R) sign' ⟨d, μ⟩ z)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (hz' : z ∈ (L' i).lossDomain sign' ⟨d, μ⟩) :
    logPlusNorm (((L' i).raw sign' ⟨d, μ⟩).jet word z) ≤
      derivLogCoeff T slot σ R *
          (TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor)) *
        (eta * U + c) +
      (derivLogAdd T slot σ R + derivLogCoeff T slot σ R *
        (TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset))) := by
  have hz'd : z ∈ (L' i).domain sign' ⟨d, μ⟩ := by
    unfold TailEvalOn.lossDomain at hz'
    split at hz'
    · exact hz'.2
    · exact hz'
  have hbelow (h : d.val < m) : z ∈ ((A.test i).geometry.room sign' ⟨d.val, h⟩).belowSide := by
    unfold TailEvalOn.lossDomain at hz'
    rw [dite_eq_left h] at hz'
    exact hz'.1
  set M : ℝ := eta * U + c
  set cF : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).lossFactor
  set cO : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).lossOffset
  set F : ℝ := TB.lossFactor + symbolConstant cF
  set O : ℝ := TB.lossOffset + symbolConstant cO
  set K : ℝ := F * M + O
  have hM : 0 ≤ M := loss_modulus_nonneg i sign j z U hz hctrl
  have hFc : ∀ q (h : p ≤ q), 0 ≤ cF q h := fun q h => (TBs q h).lossFactor_nonnegative
  have hOc : ∀ q (h : p ≤ q), 0 ≤ cO q h := fun q h => (TBs q h).lossOffset_nonnegative
  have hF : 0 ≤ F := add_nonneg TB.lossFactor_nonnegative (symbolConstant_nonneg hFc)
  have hO : 0 ≤ O := add_nonneg TB.lossOffset_nonnegative (symbolConstant_nonneg hOc)
  have hK : 0 ≤ K := by nlinarith
  have hFt : TB.lossFactor ≤ F := le_add_of_nonneg_right (symbolConstant_nonneg hFc)
  have hOt : TB.lossOffset ≤ O := le_add_of_nonneg_right (symbolConstant_nonneg hOc)
  have hdom : z ∈ (L i).domain sign' ⟨d, μ⟩ :=
    ((hL i).1 sign' ⟨d, μ⟩ z hz'd).1
  have hslot : logPlusNorm (((L i).raw sign' ⟨d, μ⟩).jet (word ++ [slot]) z) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    have hraw := TB.losses eta c hEta hc i sign j z U
      hz hctrl.1 hctrl.2 sign' ⟨d, μ⟩
      ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).loss hα) (word ++ [slot]) (slot_derivative_mem T slot σ R hword)
      (TailEvalOn.mem_lossDomain hbelow (hdom))
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFt hOt hraw
  have htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign' d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((L i).raw sign' ⟨d, pr.1⟩).jet v z) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hdomL := ((hL i).1 sign' ⟨d, μ⟩ z hz'd).2 q hq hql pr hpr hU1 hU2
    have hraw := TB.losses eta c hEta hc i sign j z U
      hz hctrl.1 hctrl.2 sign' ⟨d, pr.1⟩
      ((deriv_left_occurrence (x := ⟨d, μ⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) slot R hq hql hpr hU1).loss hα) v
      (sub_derivative_tail T slot σ R hword hv)
      (TailEvalOn.mem_lossDomain hbelow (hdomL.1))
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFt hOt hraw
  have hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < d.val)
      (pr : Space d.val × Space d.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign' d μ)
      (hU1 : UnderPrefix p π ⟨d, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨d, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((((Ls i q hq).raw sign' ⟨d, pr.2⟩).jet v z)) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hFs : cF q hq ≤ F :=
      (symbolConstant_le hFc q hq).trans (le_add_of_nonneg_left TB.lossFactor_nonnegative)
    have hOs : cO q hq ≤ O :=
      (symbolConstant_le hOc q hq).trans (le_add_of_nonneg_left TB.lossOffset_nonnegative)
    have hdomS := ((hL i).1 sign' ⟨d, μ⟩ z hz'd).2 q hq hql pr hpr hU1 hU2
    have hraw := (num q hq).losses eta c hEta hc i sign j z U
      hz hctrl.1 hctrl.2 sign' ⟨d, pr.2⟩
      ((deriv_right_occurrence (x := ⟨d, μ⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) R hq hql hpr hU2).loss hα) v
      (sub_derivative_symbol (q := q) T slot σ R hword hv)
      (TailEvalOn.mem_lossDomain hbelow (hdomS.2))
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFs hOs hraw
  have hjet := derivJet_log_le T slot σ R (L i) (fun q hq => Ls i q hq) (L' i) (hL i)
    hα.requestedMainLabel word hword hz'd K 1 0 hK le_rfl le_rfl hslot htail hsym
  have hrew : derivLogConstant T slot σ R K * (1 : ℝ) + derivLogConstant T slot σ R K * (0 : ℝ) =
      derivLogCoeff T slot σ R * F * M +
        (derivLogAdd T slot σ R + derivLogCoeff T slot σ R * O) := by
    unfold derivLogConstant K
    ring
  exact hrew ▸ hjet

/-- On a later band the derivative jet obeys the summed join-loss bound. -/
private theorem output_join_loss_log_le {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {B : DifferentiatedPacketBounds A E} (R : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B
      (fun a => Ls a q h))
    (num : ∀ q hq, Hilbert16.IndependentDerivatives.SymbolPointwiseBounds B (TBs q hq))
    (eta c : ℝ) (hEta : 0 ≤ eta) (hc : 0 ≤ c)
    (i : ι) (j : Fin m) (z : ℂ)
    (hjoin : JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c))
    {sign : Bool} {l : Fin m} {α : Space l.val} (hl : j < l)
    (hα : (A.test i).MainDemandAt (tailRequested p π R) sign ⟨l.castSucc, α⟩ z)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives)
    (hroom : z ∈ ((A.test i).geometry.room sign l).domain)
    (hz' : z ∈ (L' i).domain sign ⟨l.castSucc, α⟩) :
    logPlusNorm (((L' i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
      derivLogCoeff T slot σ R *
          (TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor)) *
        (eta * (A.test i).path.joinCost j z.re + c) +
      (derivLogAdd T slot σ R + derivLogCoeff T slot σ R *
        (TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset))) := by
  set M : ℝ := eta * (A.test i).path.joinCost j z.re + c
  set cF : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).lossFactor
  set cO : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).lossOffset
  set F : ℝ := TB.lossFactor + symbolConstant cF
  set O : ℝ := TB.lossOffset + symbolConstant cO
  set K : ℝ := F * M + O
  have hM : 0 ≤ M := join_modulus_nonneg i j z hjoin hl hroom
  have hFc : ∀ q (h : p ≤ q), 0 ≤ cF q h := fun q h => (TBs q h).lossFactor_nonnegative
  have hOc : ∀ q (h : p ≤ q), 0 ≤ cO q h := fun q h => (TBs q h).lossOffset_nonnegative
  have hF : 0 ≤ F := add_nonneg TB.lossFactor_nonnegative (symbolConstant_nonneg hFc)
  have hO : 0 ≤ O := add_nonneg TB.lossOffset_nonnegative (symbolConstant_nonneg hOc)
  have hK : 0 ≤ K := by nlinarith
  have hFt : TB.lossFactor ≤ F := le_add_of_nonneg_right (symbolConstant_nonneg hFc)
  have hOt : TB.lossOffset ≤ O := le_add_of_nonneg_right (symbolConstant_nonneg hOc)
  have hdom : z ∈ (L i).domain sign ⟨l.castSucc, α⟩ :=
    ((hL i).1 sign ⟨l.castSucc, α⟩ z hz').1
  have hslot : logPlusNorm (((L i).raw sign ⟨l.castSucc, α⟩).jet (word ++ [slot]) z) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    have hraw := TB.join_losses eta c hEta hc i j z hjoin sign l α hl
      ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).main hα) (word ++ [slot]) (slot_derivative_mem T slot σ R hword)
      hroom hdom
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFt hOt hraw
  have htail : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < l.val)
      (pr : Space l.val × Space l.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (l.castSucc) α)
      (hU1 : UnderPrefix p π ⟨l.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨l.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm (((L i).raw sign ⟨l.castSucc, pr.1⟩).jet v z) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hdomL := ((hL i).1 sign ⟨l.castSucc, α⟩ z hz').2 q hq hql pr hpr hU1 hU2
    have hraw := TB.join_losses eta c hEta hc i j z hjoin sign l pr.1 hl
      ((deriv_left_occurrence (x := ⟨l.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) slot R hq hql hpr hU1).main hα) v
      (sub_derivative_tail T slot σ R hword hv) hroom hdomL.1
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFt hOt hraw
  have hsym : ∀ (q : Fin m) (hq : p ≤ q) (hql : q.val < l.val)
      (pr : Space l.val × Space l.val)
      (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign (l.castSucc) α)
      (hU1 : UnderPrefix p π ⟨l.castSucc, pr.1⟩)
      (hU2 : UnderPrefix q 0 ⟨l.castSucc, pr.2⟩)
      (v : List (ComplexDerivativeSlot (n + k))) (hv : List.Sublist v word),
      logPlusNorm ((((Ls i q hq).raw sign ⟨l.castSucc, pr.2⟩).jet v z)) ≤ K * (1 : ℝ) + K * (0 : ℝ) := by
    intro q hq hql pr hpr hU1 hU2 v hv
    have hFs : cF q hq ≤ F :=
      (symbolConstant_le hFc q hq).trans (le_add_of_nonneg_left TB.lossFactor_nonnegative)
    have hOs : cO q hq ≤ O :=
      (symbolConstant_le hOc q hq).trans (le_add_of_nonneg_left TB.lossOffset_nonnegative)
    have hdomS := ((hL i).1 sign ⟨l.castSucc, α⟩ z hz').2 q hq hql pr hpr hU1 hU2
    have hraw := (num q hq).join_losses eta c hEta hc i j z hjoin sign l pr.2 hl
      ((deriv_right_occurrence (x := ⟨l.castSucc, α⟩) (π := π) (pr := pr)
        T.atlas (symAtlas T.atlas σ) R hq hql hpr hU2).main hα) v
      (sub_derivative_symbol (q := q) T slot σ R hword hv) hroom hdomS.2
    rw [show K * (1 : ℝ) + K * (0 : ℝ) = K by ring]
    exact le_loss_envelope hM hFs hOs hraw
  have hjet := derivJet_log_le T slot σ R (L i) (fun q hq => Ls i q hq) (L' i) (hL i)
    hα.requestedMainLabel word hword hz' K 1 0 hK le_rfl le_rfl hslot htail hsym
  have hrew : derivLogConstant T slot σ R K * (1 : ℝ) + derivLogConstant T slot σ R K * (0 : ℝ) =
      derivLogCoeff T slot σ R * F * M +
        (derivLogAdd T slot σ R + derivLogCoeff T slot σ R * O) := by
    unfold derivLogConstant K
    ring
  exact hrew ▸ hjet

/-- Sum of a list of jets, differentiated termwise at one base point. -/
private theorem differentiable_listSum {α : Type} (l : List α) (φ : α → ℂ → ℂ) {z : ℂ}
    (hφ : ∀ a ∈ l, DifferentiableAt ℝ (φ a) z) :
    DifferentiableAt ℝ (fun w => (l.map (fun a => φ a w)).sum) z := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact differentiableAt_const _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hφ a List.mem_cons_self).add
      (ih (fun b hb => hφ b (List.mem_cons_of_mem a hb)))

private theorem fderiv_listSum_apply_at {α : Type} (l : List α) (φ : α → ℂ → ℂ) {z : ℂ}
    (hφ : ∀ a ∈ l, DifferentiableAt ℝ (φ a) z) (v : ℂ) :
    fderiv ℝ (fun w => (l.map (fun a => φ a w)).sum) z v =
      (l.map (fun a => fderiv ℝ (φ a) z v)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht : ∀ b ∈ l, DifferentiableAt ℝ (φ b) z :=
      fun b hb => hφ b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]
    rw [fderiv_fun_add (hφ a List.mem_cons_self) (differentiable_listSum l φ ht), add_apply,
      ih ht]

/-- A Leibniz sum of two jet families, with a constant weight. -/
private def splitValue (lam : ℂ) (f g : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun s => (lam * f s.1 z) * g s.2 z).sum

/-- Independent defect of a jet family. -/
private def indepDefect (f : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  f ((m0, true) :: word) z - Complex.I * f ((m0, false) :: word) z

/-- Path defect of one scalar function of the base point. -/
private def pathDefectFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

private theorem list_sum_map_add {α : Type} (l : List α) (φ ψ : α → ℂ) :
    (l.map fun s => φ s + ψ s).sum = (l.map φ).sum + (l.map ψ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_sub_mul {α : Type} (l : List α) (φ ψ : α → ℂ) (c : ℂ) :
    (l.map φ).sum - c * (l.map ψ).sum = (l.map fun s => φ s - c * ψ s).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc (φ a + (l.map φ).sum) - c * (ψ a + (l.map ψ).sum)
        = (φ a - c * ψ a) + ((l.map φ).sum - c * (l.map ψ).sum) := by ring
      _ = (φ a - c * ψ a) + (l.map fun s => φ s - c * ψ s).sum := by rw [ih]
      _ = (φ a - c * ψ a) + ((l.map fun s => φ s - c * ψ s).sum) := rfl

private theorem splitValue_cons (lam : ℂ)
    (f g : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (ds : ComplexDerivativeSlot (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    splitValue lam f g (ds :: word) z =
      ((wordSplits word).map fun s => (lam * f (ds :: s.1) z) * g s.2 z).sum +
        ((wordSplits word).map fun s => (lam * f s.1 z) * g (ds :: s.2) z).sum := by
  simp only [splitValue]
  have hsplit : wordSplits (ds :: word) =
      (wordSplits word).map (fun p => (ds :: p.1, p.2)) ++
        (wordSplits word).map (fun p => (p.1, ds :: p.2)) := rfl
  rw [hsplit, List.map_append, List.sum_append, List.map_map, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left ?_)
    intro p _
    rfl
  · refine congrArg List.sum (List.map_congr_left ?_)
    intro p _
    rfl

/-- The independent defect passes through a Leibniz sum as `(Df) g + f (Dg)`. -/
private theorem indepDefect_split (lam : ℂ)
    (f g : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (splitValue lam f g) m0 word z =
      ((wordSplits word).map fun s => (lam * indepDefect f m0 s.1 z) * g s.2 z).sum +
        ((wordSplits word).map fun s => (lam * f s.1 z) * indepDefect g m0 s.2 z).sum := by
  unfold indepDefect
  rw [splitValue_cons, splitValue_cons]
  have hleft := list_sum_sub_mul (wordSplits word)
    (fun s => (lam * f ((m0, true) :: s.1) z) * g s.2 z)
    (fun s => (lam * f ((m0, false) :: s.1) z) * g s.2 z) Complex.I
  have hright := list_sum_sub_mul (wordSplits word)
    (fun s => (lam * f s.1 z) * g ((m0, true) :: s.2) z)
    (fun s => (lam * f s.1 z) * g ((m0, false) :: s.2) z) Complex.I
  calc
      (((wordSplits word).map fun s => (lam * f ((m0, true) :: s.1) z) * g s.2 z).sum +
          ((wordSplits word).map fun s => (lam * f s.1 z) * g ((m0, true) :: s.2) z).sum) -
        Complex.I *
          (((wordSplits word).map fun s => (lam * f ((m0, false) :: s.1) z) * g s.2 z).sum +
            ((wordSplits word).map fun s =>
              (lam * f s.1 z) * g ((m0, false) :: s.2) z).sum)
        = (((wordSplits word).map fun s => (lam * f ((m0, true) :: s.1) z) * g s.2 z).sum -
            Complex.I *
              ((wordSplits word).map fun s =>
                (lam * f ((m0, false) :: s.1) z) * g s.2 z).sum) +
          (((wordSplits word).map fun s => (lam * f s.1 z) * g ((m0, true) :: s.2) z).sum -
            Complex.I *
              ((wordSplits word).map fun s =>
                (lam * f s.1 z) * g ((m0, false) :: s.2) z).sum) := by ring
    _ = ((wordSplits word).map fun s =>
          (lam * f ((m0, true) :: s.1) z) * g s.2 z -
            Complex.I * ((lam * f ((m0, false) :: s.1) z) * g s.2 z)).sum +
        ((wordSplits word).map fun s =>
          (lam * f s.1 z) * g ((m0, true) :: s.2) z -
            Complex.I * ((lam * f s.1 z) * g ((m0, false) :: s.2) z)).sum := by
        rw [hleft, hright]
    _ = ((wordSplits word).map fun s => (lam * indepDefect f m0 s.1 z) * g s.2 z).sum +
        ((wordSplits word).map fun s => (lam * f s.1 z) * indepDefect g m0 s.2 z).sum := by
        unfold indepDefect
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg List.sum (List.map_congr_left ?_)
          intro s _
          ring
        · refine congrArg List.sum (List.map_congr_left ?_)
          intro s _
          ring

private theorem pathDefect_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    pathDefectFun (fun w => c * f w) z = c * pathDefectFun f z := by
  unfold pathDefectFun
  rw [fderiv_const_mul hf c]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem pathDefect_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectFun (fun w => f w * g w) z =
      pathDefectFun f z * g z + f z * pathDefectFun g z := by
  unfold pathDefectFun
  have hI := fderiv_fun_mul hf hg
  rw [hI]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem pathDefect_listSum {α : Type} (l : List α) (φ : α → ℂ → ℂ) {z : ℂ}
    (hφ : ∀ a ∈ l, DifferentiableAt ℝ (φ a) z) :
    pathDefectFun (fun w => (l.map (fun a => φ a w)).sum) z =
      (l.map (fun a => pathDefectFun (φ a) z)).sum := by
  unfold pathDefectFun
  rw [fderiv_listSum_apply_at l φ hφ, fderiv_listSum_apply_at l φ hφ]
  exact list_sum_sub_mul l (fun a => fderiv ℝ (φ a) z Complex.I)
    (fun a => fderiv ℝ (φ a) z 1) Complex.I

/-- The path defect passes through a Leibniz sum as `(Df) g + f (Dg)`. -/
private theorem pathDefect_split (lam : ℂ)
    (f g : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hf : ∀ u, DifferentiableAt ℝ (f u) z) (hg : ∀ u, DifferentiableAt ℝ (g u) z) :
    pathDefectFun (splitValue lam f g word) z =
      ((wordSplits word).map fun s => (lam * pathDefectFun (f s.1) z) * g s.2 z).sum +
        ((wordSplits word).map fun s => (lam * f s.1 z) * pathDefectFun (g s.2) z).sum := by
  have hterm : ∀ s ∈ wordSplits word,
      DifferentiableAt ℝ (fun w => (lam * f s.1 w) * g s.2 w) z := by
    intro s _
    exact ((hf s.1).const_mul lam).mul (hg s.2)
  rw [show pathDefectFun (splitValue lam f g word) z =
      pathDefectFun (fun w =>
        ((wordSplits word).map fun s => (lam * f s.1 w) * g s.2 w).sum) z by
      rfl]
  rw [pathDefect_listSum (wordSplits word) (fun s w => (lam * f s.1 w) * g s.2 w) hterm]
  have hpoint : (wordSplits word).map
        (fun s => pathDefectFun (fun w => (lam * f s.1 w) * g s.2 w) z) =
      (wordSplits word).map fun s =>
        (lam * pathDefectFun (f s.1) z) * g s.2 z +
          (lam * f s.1 z) * pathDefectFun (g s.2) z := by
    refine List.map_congr_left ?_
    intro s hs
    rw [pathDefect_mul ((hf s.1).const_mul lam) (hg s.2), pathDefect_const_mul (hf s.1)]
  rw [hpoint, list_sum_map_add]

/-- The test path is differentiable on a band room. -/
private theorem input_differentiableAt {R : PacketRequest m n k b}
    (Pt : PacketTest F n b R) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (Pt.geometry.room sign j).domain) :
    DifferentiableAt ℝ Pt.input z := by
  have ho : DifferentiableAt ℝ Pt.ordinary.value z :=
    (Pt.ordinary.holomorphic z (Pt.room_ordinary_range hz).1).differentiableAt.restrictScalars ℝ
  have hf : DifferentiableAt ℝ Pt.path.freeLog z :=
    (Pt.path.freeLog_analytic z (Pt.geometry.path_domain sign j hz)).differentiableAt.restrictScalars ℝ
  rw [differentiableAt_pi] at ho hf ⊢
  intro idx
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
  · simpa only [PacketTest.input, Fin.append_left] using ho i
  · have hexp : DifferentiableAt ℝ Complex.exp (Pt.path.freeLog z i) :=
      analyticAt_cexp.differentiableAt.restrictScalars ℝ
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using hexp.comp z (hf i)

/-- Inside its open domain a jet is differentiable along the test input,
03-separation.tex:67–76 and 04-calculus.tex:95–109,356–402. -/
private theorem eval_jet_differentiableAt {R : PacketRequest m n k b}
    (Pt : PacketTest F n b R) (sign : Bool) (j : Fin m)
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (V : LiftedEvaluation g D Pt.input)
    {z : ℂ} (hop : IsOpen D) (hdom : z ∈ D)
    (hz : z ∈ (Pt.geometry.room sign j).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    DifferentiableAt ℝ (V.jet word) z := by
  obtain ⟨W, r, hWopen, hzW, _, hrep⟩ := V.locally_represented z hdom
  have heq : V.jet word =ᶠ[𝓝 z]
      fun w => complexIndependentJet word (g.value r) (Pt.input w) := by
    filter_upwards [((hWopen.inter hop).mem_nhds ⟨hzW, hdom⟩)]
      with w hw
    exact (hrep w hw).2 word
  have hdiff : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (Pt.input z) :=
    smooth_jets_differentiable (g.value r) (g.domain r) (g.domain_open r) (g.smooth r)
      word (Pt.input z) (hrep z ⟨hzW, hdom⟩).1
  exact (hdiff.comp z (input_differentiableAt Pt sign j hz)).congr_of_eventuallyEq heq

private theorem foldr_max_lt {l : List ℝ} {b M : ℝ} (hb : b < M) (hl : ∀ a ∈ l, a < M) :
    l.foldr max b < M := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_lt (hl a List.mem_cons_self)
      (ih (fun x hx => hl x (List.mem_cons_of_mem a hx)))

private theorem foldr_min_le_init {l : List ℝ} {b : ℝ} : l.foldr min b ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_trans (min_le_right _ _) ih

private theorem foldr_min_le_mem {l : List ℝ} {a b : ℝ} (ha : a ∈ l) : l.foldr min b ≤ a := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih ha)

private theorem foldr_min_pos {l : List ℝ} {b : ℝ} (hb : 0 < b) (hl : ∀ a ∈ l, 0 < a) :
    0 < l.foldr min b := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact lt_min (hl a List.mem_cons_self)
      (ih (fun x hx => hl x (List.mem_cons_of_mem a hx)))

private theorem le_foldr_nat_max_init {l : List ℕ} {b : ℕ} : b ≤ l.foldr Nat.max b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (Nat.le_max_right _ _)

private theorem le_foldr_nat_max_mem {l : List ℕ} {a b : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr Nat.max b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact le_trans (ih ha) (Nat.le_max_right _ _)

private theorem nat_sum_le_length_mul (l : List ℕ) (B : ℕ) (h : ∀ a ∈ l, a ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha : a ≤ B := h a List.mem_cons_self
    have ht : t.sum ≤ t.length * B :=
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have hsum : B + t.length * B = (t.length + 1) * B := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one]
    exact (Nat.add_le_add ha ht).trans (le_of_eq hsum)

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  rw [List.length_flatMap]
  refine le_trans (nat_sum_le_length_mul _ B ?_) ?_
  · intro n hn
    rcases List.mem_map.mp hn with ⟨a, ha, rfl⟩
    exact h a ha
  · simp [List.length_map]

private theorem attach_flatMap_length_le {α β : Type} (l : List α)
    (f : {x // x ∈ l} → List β) (B : ℕ) (h : ∀ a, (f a).length ≤ B) :
    (l.attach.flatMap f).length ≤ l.length * B := by
  rw [List.length_flatMap]
  refine le_trans (nat_sum_le_length_mul _ B ?_) ?_
  · intro n hn
    rcases List.mem_map.mp hn with ⟨a, _, rfl⟩
    exact h a
  · simp [List.length_map, List.length_attach]

private theorem finset_flatMap_length_le {α β : Type} (s : Finset α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ s, (f a).length ≤ B) : (s.toList.flatMap f).length ≤ s.card * B := by
  refine le_trans (flatMap_length_le s.toList f B ?_) ?_
  · intro a ha
    exact h a (Finset.mem_toList.mp ha)
  · simp [Finset.length_toList]

private theorem indepDefect_add
    (f g : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => f w t + g w t) m0 word z =
      indepDefect f m0 word z + indepDefect g m0 word z := by
  unfold indepDefect
  ring

private theorem indepDefect_zero (m0 : Fin (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun _ _ => (0 : ℂ)) m0 word z = 0 := by
  unfold indepDefect
  simp

private theorem indepDefect_finset {ι : Type} (s : Finset ι)
    (φ : ι → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => ∑ i ∈ s, φ i w t) m0 word z =
      ∑ i ∈ s, indepDefect (φ i) m0 word z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact indepDefect_zero m0 word z
  | insert a s ha ih =>
    have hfun : (fun w t => ∑ i ∈ insert a s, φ i w t) =
        fun w t => φ a w t + ∑ i ∈ s, φ i w t := by
      funext w t
      simp [Finset.sum_insert ha]
    rw [hfun, indepDefect_add, ih, Finset.sum_insert ha]

private theorem pathDefect_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefectFun (fun w => f w + g w) z = pathDefectFun f z + pathDefectFun g z := by
  unfold pathDefectFun
  rw [fderiv_fun_add hf hg]
  simp only [add_apply]
  ring

private theorem differentiable_finsetSum {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℂ) {z : ℂ}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    DifferentiableAt ℝ (fun t => ∑ i ∈ s, φ i t) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact differentiableAt_const 0
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, φ i t) = fun t => φ a t + ∑ i ∈ s, φ i t := by
      funext t
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)))

private theorem pathDefect_finset {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℂ) {z : ℂ}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    pathDefectFun (fun t => ∑ i ∈ s, φ i t) z = ∑ i ∈ s, pathDefectFun (φ i) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold pathDefectFun
    simp
  | insert a s ha ih =>
    have hsub : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z :=
      fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t => ∑ i ∈ insert a s, φ i t) = fun t => φ a t + ∑ i ∈ s, φ i t := by
      funext t
      simp [Finset.sum_insert ha]
    rw [hfun, pathDefect_add (hφ a (Finset.mem_insert_self a s))
      (differentiable_finsetSum s φ hsub), ih hsub, Finset.sum_insert ha]

private theorem sum_fin_get {α : Type} (l : List α) (f : α → ℂ) :
    ∑ q : Fin l.length, f (l.get q) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      List.get_cons_zero]
    have htail : ∑ i : Fin l.length, f ((a :: l).get i.succ) =
        ∑ i : Fin l.length, f (l.get i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp
    rw [htail, ih]

private theorem indepDefect_list {α : Type} (l : List α)
    (φ : α → List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => (l.map (fun a => φ a w t)).sum) m0 word z =
      (l.map (fun a => indepDefect (φ a) m0 word z)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact indepDefect_zero m0 word z
  | cons a l ih =>
    have hfun : (fun w t => ((a :: l).map (fun b => φ b w t)).sum) =
        fun w t => φ a w t + (l.map (fun b => φ b w t)).sum := by
      funext w t
      simp
    rw [hfun, indepDefect_add, ih]
    simp

private theorem pathDefect_zero {z : ℂ} : pathDefectFun (fun _ => (0 : ℂ)) z = 0 := by
  unfold pathDefectFun
  simp

/-- On the open band room the independent defect of the derivative jet is the
slot defect plus the independent defects of the live band jets. -/
private theorem deriv_indep_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (m0 : Fin (n + k))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α) :
    indepDefect (fun w t => (L'.raw sign ⟨j.castSucc, α⟩).jet w t) m0 word z =
      indepDefect (fun w t => (L.raw sign ⟨j.castSucc, α⟩).jet (w ++ [slot]) t) m0 word z +
        ((derivBands (p := p) j).map (fun q =>
          indepDefect (fun w t => bandJet T slot σ L Ls sign j α q w t) m0 word z)).sum := by
  have hjet : ∀ w t, t ∈ L'.domain sign ⟨j.castSucc, α⟩ →
      (L'.raw sign ⟨j.castSucc, α⟩).jet w t =
        (L.raw sign ⟨j.castSucc, α⟩).jet (w ++ [slot]) t +
          ((derivBands (p := p) j).map (fun q => bandJet T slot σ L Ls sign j α q w t)).sum := by
    intro w t ht
    exact derivJet_eq T slot σ L Ls L' hL w ht hreach
  unfold indepDefect
  beta_reduce
  rw [hjet ((m0, true) :: word) z hdom, hjet ((m0, false) :: word) z hdom]
  have hslot : (L.raw sign ⟨j.castSucc, α⟩).jet (((m0, true) :: word) ++ [slot]) z -
      Complex.I * (L.raw sign ⟨j.castSucc, α⟩).jet (((m0, false) :: word) ++ [slot]) z =
      indepDefect (fun w t => (L.raw sign ⟨j.castSucc, α⟩).jet (w ++ [slot]) t) m0 word z := by
    unfold indepDefect
    rfl
  have hlist := indepDefect_list (derivBands (p := p) j)
    (fun q w t => bandJet T slot σ L Ls sign j α q w t) m0 word z
  unfold indepDefect at hlist
  have hbands : ((derivBands (p := p) j).map
        (fun q => bandJet T slot σ L Ls sign j α q ((m0, true) :: word) z)).sum -
      Complex.I * ((derivBands (p := p) j).map
        (fun q => bandJet T slot σ L Ls sign j α q ((m0, false) :: word) z)).sum =
      ((derivBands (p := p) j).map (fun q =>
        indepDefect (fun w t => bandJet T slot σ L Ls sign j α q w t) m0 word z)).sum := by
    simpa [indepDefect] using hlist
  calc
      ((L.raw sign ⟨j.castSucc, α⟩).jet (((m0, true) :: word) ++ [slot]) z +
          ((derivBands (p := p) j).map
            (fun q => bandJet T slot σ L Ls sign j α q ((m0, true) :: word) z)).sum) -
        Complex.I * ((L.raw sign ⟨j.castSucc, α⟩).jet (((m0, false) :: word) ++ [slot]) z +
          ((derivBands (p := p) j).map
            (fun q => bandJet T slot σ L Ls sign j α q ((m0, false) :: word) z)).sum)
        = ((L.raw sign ⟨j.castSucc, α⟩).jet (((m0, true) :: word) ++ [slot]) z -
            Complex.I * (L.raw sign ⟨j.castSucc, α⟩).jet (((m0, false) :: word) ++ [slot]) z) +
          (((derivBands (p := p) j).map
              (fun q => bandJet T slot σ L Ls sign j α q ((m0, true) :: word) z)).sum -
            Complex.I * ((derivBands (p := p) j).map
              (fun q => bandJet T slot σ L Ls sign j α q ((m0, false) :: word) z)).sum) := by ring
    _ = indepDefect (fun w t => (L.raw sign ⟨j.castSucc, α⟩).jet (w ++ [slot]) t) m0 word z +
          ((derivBands (p := p) j).map (fun q =>
            indepDefect (fun w t => bandJet T slot σ L Ls sign j α q w t) m0 word z)).sum := by
        rw [hslot, hbands]

/-- A live Leibniz factor is a product of differentiable jets on the output room;
a dead factor is zero. -/
private theorem pairLeibniz_differentiableAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val} {q : Fin m}
    (hq : p ≤ q) (hql : q.val < j.val) (left right : Space j.val)
    (hmem : (left, right) ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    DifferentiableAt ℝ
      (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) z := by
  by_cases hboth : UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩
  · have hU1 : UnderPrefix p π ⟨j.castSucc, left⟩ := hboth.1
    have hU2 : UnderPrefix q 0 ⟨j.castSucc, right⟩ := hboth.2
    have hfun : (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) =
        fun t => ((wordSplits word).map fun s =>
          (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
              (L.raw sign ⟨j.castSucc, left⟩).jet s.1 t) *
            ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 t).sum := by
      funext t
      unfold pairLeibniz
      rw [ite_eq_left hboth]
    rw [hfun]
    have hleftDom : z ∈ L.domain sign ⟨j.castSucc, left⟩ := by
      exact ((hL.1 sign ⟨j.castSucc, α⟩ z hdom).2 q hq hql (left, right) hmem hU1 hU2).1
    have hrightDom : z ∈ (Ls q hq).domain sign ⟨j.castSucc, right⟩ := by
      exact ((hL.1 sign ⟨j.castSucc, α⟩ z hdom).2 q hq hql (left, right) hmem hU1 hU2).2
    refine differentiable_listSum (wordSplits word)
      (fun s t => (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          (L.raw sign ⟨j.castSucc, left⟩).jet s.1 t) *
        ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 t) ?_
    intro s _
    exact ((eval_jet_differentiableAt (A.test a) sign j
        (L.raw sign ⟨j.castSucc, left⟩) (L.domain_open _ _) hleftDom hz s.1).const_mul
          ((left ⟨q.val, hql⟩ : ℝ) : ℂ)).mul
      (eval_jet_differentiableAt (A.test a) sign j
        ((Ls q hq).raw sign ⟨j.castSucc, right⟩) ((Ls q hq).domain_open _ _) hrightDom hz s.2)
  · have hfun : (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) =
        fun _ => (0 : ℂ) := by
      funext t
      unfold pairLeibniz
      rw [ite_eq_right hboth]
    rw [hfun]
    exact differentiableAt_const 0

/-- Each band jet is differentiable on the output room. -/
private theorem bandJet_differentiableAt {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    {q : Fin m} (hqmem : q ∈ derivBands (p := p) j)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    DifferentiableAt ℝ (fun t => bandJet T slot σ L Ls sign j α q word t) z := by
  obtain ⟨hq, hql⟩ := mem_derivBands hqmem
  have hfun : (fun t => bandJet T slot σ L Ls sign j α q word t) =
      fun t => ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α,
        pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word t := by
    funext t
    unfold bandJet
    rw [dite_eq_left hq, dite_eq_left hql]
  rw [hfun]
  refine differentiable_finsetSum
    (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α))
    (fun idx t => pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word t) ?_
  intro idx _
  exact pairLeibniz_differentiableAt T slot σ L Ls L' hL hq hql idx.val.1 idx.val.2
    idx.property hdom word hz

/-- On the open band room the path defect of the derivative jet is the slot
defect plus the path defects of the band jets. -/
private theorem deriv_path_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain)
    (hreach : reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α) :
    pathDefectFun (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) z =
      pathDefectFun (fun t => (L.raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) t) z +
        ((derivBands (p := p) j).map (fun q =>
          pathDefectFun (fun t => bandJet T slot σ L Ls sign j α q word t) z)).sum := by
  have hopen := L'.domain_open sign ⟨j.castSucc, α⟩
  have hslotDom : z ∈ L.domain sign ⟨j.castSucc, α⟩ := by
    exact (hL.1 sign ⟨j.castSucc, α⟩ z hdom).1
  have heq : (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) =ᶠ[𝓝 z]
      fun t => (L.raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) t +
        ((derivBands (p := p) j).map
          (fun q => bandJet T slot σ L Ls sign j α q word t)).sum := by
    filter_upwards [hopen.mem_nhds hdom] with t ht
    exact derivJet_eq T slot σ L Ls L' hL word ht hreach
  have hslotDiff : DifferentiableAt ℝ
      (fun t => (L.raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) t) z :=
    eval_jet_differentiableAt (A.test a) sign j (L.raw sign ⟨j.castSucc, α⟩)
      (L.domain_open _ _) hslotDom hz (word ++ [slot])
  have hbandDiff : ∀ q ∈ derivBands (p := p) j,
      DifferentiableAt ℝ (fun t => bandJet T slot σ L Ls sign j α q word t) z :=
    fun q hq => bandJet_differentiableAt T slot σ L Ls L' hL hdom hq word hz
  have hsumDiff : DifferentiableAt ℝ (fun t =>
      ((derivBands (p := p) j).map
        (fun q => bandJet T slot σ L Ls sign j α q word t)).sum) z :=
    differentiable_listSum (derivBands (p := p) j)
      (fun q t => bandJet T slot σ L Ls sign j α q word t) hbandDiff
  have hagree : pathDefectFun (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) z =
      pathDefectFun (fun t =>
        (L.raw sign ⟨j.castSucc, α⟩).jet (word ++ [slot]) t +
          ((derivBands (p := p) j).map
            (fun q => bandJet T slot σ L Ls sign j α q word t)).sum) z := by
    unfold pathDefectFun
    rw [heq.fderiv_eq]
  have hsplit := pathDefect_add hslotDiff hsumDiff
  have hlist := pathDefect_listSum (derivBands (p := p) j)
    (fun q t => bandJet T slot σ L Ls sign j α q word t) hbandDiff
  rw [hagree, hsplit, hlist]

/-- A live Leibniz factor is the weighted split of the two jets. -/
private theorem pairLeibniz_live_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val)
    (hboth : UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word z =
      splitValue (((left ⟨q.val, hql⟩ : ℝ) : ℂ))
        (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t)
        (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t) word z := by
  unfold pairLeibniz splitValue
  rw [ite_eq_left hboth]

/-- A dead Leibniz factor is zero. -/
private theorem pairLeibniz_dead_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val)
    (hdead : ¬ (UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩))
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word z = 0 := by
  unfold pairLeibniz
  rw [ite_eq_right hdead]

/-- The independent defect of one band jet is the sum of the fiber defects. -/
private theorem band_indep_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j : Fin m} {α : Space j.val} {q : Fin m}
    (hq : p ≤ q) (hql : q.val < j.val)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => bandJet T slot σ L Ls sign j α q w t) m0 word z =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α,
        indepDefect (fun w t =>
          pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 w t) m0 word z := by
  have hfun : (fun w t => bandJet T slot σ L Ls sign j α q w t) =
      fun w t => ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α,
        pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 w t := by
    funext w t
    unfold bandJet
    rw [dite_eq_left hq, dite_eq_left hql]
  rw [hfun]
  simpa using indepDefect_finset
    (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α))
    (fun idx w t => pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 w t)
    m0 word z

/-- The path defect of one band jet is the sum of the fiber defects. -/
private theorem band_path_eq {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    {q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    pathDefectFun (fun t => bandJet T slot σ L Ls sign j α q word t) z =
      ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α,
        pathDefectFun (fun t =>
          pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word t) z := by
  have hfun : (fun t => bandJet T slot σ L Ls sign j α q word t) =
      fun t => ∑ idx : RawProductIndex (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α,
        pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word t := by
    funext t
    unfold bandJet
    rw [dite_eq_left hq, dite_eq_left hql]
  rw [hfun]
  refine pathDefect_finset
    (Finset.univ : Finset (RawProductIndex (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α))
    (fun idx t => pairLeibniz T slot σ (sign := sign) L Ls hq hql idx.val.1 idx.val.2 word t) ?_
  intro idx _
  exact pairLeibniz_differentiableAt T slot σ L Ls L' hL hq hql idx.val.1 idx.val.2
    idx.property hdom word hz

/-- Independent defect of a live fiber, as `(Df) g + f (Dg)`. -/
private theorem pair_indep_live {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val)
    (hboth : UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right w t)
        m0 word z =
      ((wordSplits word).map fun s =>
        ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
            indepDefect (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t) m0 s.1 z) *
          ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 z)).sum +
      ((wordSplits word).map fun s =>
        ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
            (L.raw sign ⟨j.castSucc, left⟩).jet s.1 z) *
          indepDefect (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t)
            m0 s.2 z)).sum := by
  have hfun : (fun w t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right w t) =
      splitValue (((left ⟨q.val, hql⟩ : ℝ) : ℂ))
        (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t)
        (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t) := by
    funext w t
    exact pairLeibniz_live_eq T slot σ L Ls hq hql left right hboth w t
  rw [hfun]
  exact indepDefect_split (((left ⟨q.val, hql⟩ : ℝ) : ℂ))
    (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t)
    (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t) m0 word z

/-- Independent defect of a dead fiber vanishes. -/
private theorem pair_indep_dead {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val)
    (hdead : ¬ (UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩))
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right w t)
        m0 word z = 0 := by
  have hfun : (fun w t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right w t) =
      fun _ _ => (0 : ℂ) := by
    funext w t
    exact pairLeibniz_dead_eq T slot σ L Ls hq hql left right hdead w t
  rw [hfun]
  exact indepDefect_zero m0 word z

/-- Path defect of a live fiber, as `(Df) g + f (Dg)`. -/
private theorem pair_path_live {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val} {q : Fin m}
    (hq : p ≤ q) (hql : q.val < j.val) (left right : Space j.val)
    (hmem : (left, right) ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
    (hboth : UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩)
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    pathDefectFun (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) z =
      ((wordSplits word).map fun s =>
        ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
            pathDefectFun (fun t => (L.raw sign ⟨j.castSucc, left⟩).jet s.1 t) z) *
          ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 z)).sum +
      ((wordSplits word).map fun s =>
        ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
            (L.raw sign ⟨j.castSucc, left⟩).jet s.1 z) *
          pathDefectFun (fun t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 t) z)).sum := by
  have hU1 : UnderPrefix p π ⟨j.castSucc, left⟩ := hboth.1
  have hU2 : UnderPrefix q 0 ⟨j.castSucc, right⟩ := hboth.2
  have hleftDom : z ∈ L.domain sign ⟨j.castSucc, left⟩ := by
    exact ((hL.1 sign ⟨j.castSucc, α⟩ z hdom).2 q hq hql (left, right) hmem hU1 hU2).1
  have hrightDom : z ∈ (Ls q hq).domain sign ⟨j.castSucc, right⟩ := by
    exact ((hL.1 sign ⟨j.castSucc, α⟩ z hdom).2 q hq hql (left, right) hmem hU1 hU2).2
  have hfun : (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) =
      splitValue (((left ⟨q.val, hql⟩ : ℝ) : ℂ))
        (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t)
        (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t) word := by
    funext t
    exact pairLeibniz_live_eq T slot σ L Ls hq hql left right hboth word t
  rw [hfun]
  exact pathDefect_split (((left ⟨q.val, hql⟩ : ℝ) : ℂ))
    (fun u t => (L.raw sign ⟨j.castSucc, left⟩).jet u t)
    (fun u t => ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet u t) word
    (fun u => eval_jet_differentiableAt (A.test a) sign j
      (L.raw sign ⟨j.castSucc, left⟩) (L.domain_open _ _) hleftDom hz u)
    (fun u => eval_jet_differentiableAt (A.test a) sign j
      ((Ls q hq).raw sign ⟨j.castSucc, right⟩) ((Ls q hq).domain_open _ _) hrightDom hz u)

/-- Path defect of a dead fiber vanishes. -/
private theorem pair_path_dead {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    {sign : Bool} {j q : Fin m} (hq : p ≤ q) (hql : q.val < j.val)
    (left right : Space j.val)
    (hdead : ¬ (UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩))
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    pathDefectFun (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) z =
      0 := by
  have hfun : (fun t => pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) =
      fun _ => (0 : ℂ) := by
    funext t
    exact pairLeibniz_dead_eq T slot σ L Ls hq hql left right hdead word t
  rw [hfun]
  exact pathDefect_zero

/-- The independent defect of a slot-extended jet is the defect at the extended word. -/
private theorem slot_indep_shift
    (jet : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    indepDefect (fun w t => jet (w ++ [slot]) t) m0 word z =
      indepDefect jet m0 (word ++ [slot]) z := by
  unfold indepDefect
  beta_reduce
  rw [List.cons_append, List.cons_append]

private theorem lifted_eq_indep
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation g D input)
    (m0 : Fin (n + k)) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    liftedDefect V word (.independent m0) z =
      indepDefect (fun w t => V.jet w t) m0 word z := by
  unfold liftedDefect indepDefect
  rfl

private theorem lifted_eq_path
    {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    liftedDefect V word .path z =
      pathDefectFun (fun t => V.jet word t) z := by
  unfold liftedDefect pathDefectFun
  rfl

/-- One live Leibniz split, summed, is the defect of that fiber. -/
private theorem pair_split_sum {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    (sign : Bool) (j : Fin m) (α : Space j.val) (q : Fin m)
    (hq : p ≤ q) (hql : q.val < j.val) (left right : Space j.val)
    (hmem : (left, right) ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α)
    (hboth : UnderPrefix p π ⟨j.castSucc, left⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, right⟩)
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain) :
    ((wordSplits word).map fun s =>
      ((((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          ((Ls q hq).raw sign ⟨j.castSucc, right⟩).jet s.2 z) *
        liftedDefect (L.raw sign ⟨j.castSucc, left⟩) s.1 direction z +
      (((left ⟨q.val, hql⟩ : ℝ) : ℂ) *
          (L.raw sign ⟨j.castSucc, left⟩).jet s.1 z) *
        liftedDefect ((Ls q hq).raw sign ⟨j.castSucc, right⟩) s.2 direction z)).sum =
    match direction with
    | .independent m0 =>
        indepDefect (fun w t =>
          pairLeibniz T slot σ (sign := sign) L Ls hq hql left right w t) m0 word z
    | .path =>
        pathDefectFun (fun t =>
          pairLeibniz T slot σ (sign := sign) L Ls hq hql left right word t) z := by
  cases direction with
  | independent m0 =>
      dsimp only
      rw [pair_indep_live T slot σ (sign := sign) L Ls hq hql left right hboth m0 word z,
        list_sum_map_add]
      refine congrArg₂ HAdd.hAdd ?_ ?_
      · apply congrArg List.sum
        refine List.map_congr_left ?_
        intro s _
        rw [lifted_eq_indep]
        ring
      · apply congrArg List.sum
        refine List.map_congr_left ?_
        intro s _
        rw [lifted_eq_indep]
  | path =>
      dsimp only
      rw [pair_path_live T slot σ (sign := sign) L Ls L' hL hq hql left right hmem hboth hdom
        word hz, list_sum_map_add]
      refine congrArg₂ HAdd.hAdd ?_ ?_
      · apply congrArg List.sum
        refine List.map_congr_left ?_
        intro s _
        rw [lifted_eq_path]
        ring
      · apply congrArg List.sum
        refine List.map_congr_left ?_
        intro s _
        rw [lifted_eq_path]

private theorem sum_attach_map {α : Type} (l : List α) (f : α → ℂ) :
    ((l.attach.map fun i => f i.1).sum) = (l.map f).sum := by
  have hmap : (l.attach.map fun i => f i.1) = l.map f := List.attach_map_val (l := l) (f := f)
  rw [hmap]

/-- Below the owning band an unreachable label has no slot term, so its derivative raw is the
zero function and every jet of it vanishes. -/
private theorem lowJet_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S : PacketRequest m n k b}
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : d.val ≤ p.val)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z = 0 := by
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign ⟨d, μ⟩
  have hslot : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign ⟨d, μ⟩ =
      liftedConstant Tag (n + k) 0 := by
    unfold derivRaw derivSlotTerm
    rw [ite_eq_left hlevel, ite_eq_right hunreach]
  have hfun := hraw.trans hslot
  let Ev := hfun ▸ (L'.raw sign ⟨d, μ⟩)
  have hEvjet : Ev.jet word z = (L'.raw sign ⟨d, μ⟩).jet word z :=
    jet_transport hfun (L'.raw sign ⟨d, μ⟩) word z
  obtain ⟨_, r, _, hzW, _, hlocal⟩ := Ev.locally_represented z hz'
  have hval : (liftedConstant Tag (n + k) 0).value r = fun _ => (0 : ℂ) := rfl
  rw [← hEvjet, (hlocal z ⟨hzW, hz'⟩).2 word, hval]
  exact complexIndependentJet_zero word _

/-- Above the owning band an unreachable label has no slot term: its derivative jet is the
mixed fold, read on the representative of the derivative evaluation. -/
private theorem highJet_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S : PacketRequest m n k b}
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hlevel : ¬ d.val ≤ p.val)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.lt_succ_iff.mp d.isLt) μ) :
    ∃ r : (derivFoldAt T slot σ sign ⟨d, μ⟩).Representative,
      (A.test a).input z ∈ (derivFoldAt T slot σ sign ⟨d, μ⟩).domain r ∧
      (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r = levelLift E sign d ∧
      (L'.raw sign ⟨d, μ⟩).jet word z =
        foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) (derivBandsAt (p := p) ⟨d, μ⟩) r word
          ((A.test a).input z) := by
  have hraw := (derivAtlas_spec T slot σ).2.2.2 sign ⟨d, μ⟩
  have hnot : ¬ (⟨d, μ⟩ : PacketLabel m).1.val ≤ p.val := hlevel
  have hhigh : derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign ⟨d, μ⟩ =
      liftedAdd (liftedConstant Tag (n + k) 0)
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ⟨d, μ⟩) := by
    unfold derivRaw derivSlotTerm
    rw [ite_eq_right hnot, ite_eq_right hunreach]
  have hfun := hraw.trans hhigh
  let Ev := hfun ▸ (L'.raw sign ⟨d, μ⟩)
  have hEvjet : Ev.jet word z = (L'.raw sign ⟨d, μ⟩).jet word z :=
    jet_transport hfun (L'.raw sign ⟨d, μ⟩) word z
  have hEvlift : Ev.lift = (L'.raw sign ⟨d, μ⟩).lift :=
    lift_transport hfun (L'.raw sign ⟨d, μ⟩)
  obtain ⟨_, r, _, hzW, htag, hlocal⟩ := Ev.locally_represented z hz'
  have hin : (A.test a).input z ∈
      (liftedAdd (liftedConstant Tag (n + k) 0)
        (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ⟨d, μ⟩)).domain r :=
    (hlocal z ⟨hzW, hz'⟩).1
  have hjetR := (hlocal z ⟨hzW, hz'⟩).2 word
  have hsplit := addJet_eq r word hin
  have hconst : complexIndependentJet word ((liftedConstant Tag (n + k) 0).value r.repF)
      ((A.test a).input z) = 0 := by
    have hval : (liftedConstant Tag (n + k) 0).value r.repF = fun _ => (0 : ℂ) := rfl
    rw [hval]
    exact complexIndependentJet_zero word _
  have hfold := foldJet_eq (derivPiece T slot σ sign ⟨d, μ⟩) (derivBandsAt (p := p) ⟨d, μ⟩)
    r.repG word (by
      dsimp only [mixedRaw, derivFoldAt, derivBandsAt, derivPiece]
      exact hin.2)
  have htagG : (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG = levelLift E sign d := by
    calc (derivFoldAt T slot σ sign ⟨d, μ⟩).tag r.repG
        = r.lift := by
          dsimp only [derivFoldAt, derivBandsAt, derivPiece, mixedRaw]
          exact r.coherentG
      _ = Ev.lift := htag
      _ = (L'.raw sign ⟨d, μ⟩).lift := hEvlift
      _ = levelLift E sign d := tail_raw_lift L' sign d μ
  refine ⟨r.repG, ?_, htagG, ?_⟩
  · dsimp only [derivFoldAt, derivBandsAt, derivPiece, mixedRaw]
    exact hin.2
  calc (L'.raw sign ⟨d, μ⟩).jet word z
      = Ev.jet word z := hEvjet.symm
    _ = complexIndependentJet word ((liftedAdd (liftedConstant Tag (n + k) 0)
          (mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ⟨d, μ⟩)).value r)
          ((A.test a).input z) := hjetR
    _ = complexIndependentJet word ((liftedConstant Tag (n + k) 0).value r.repF)
          ((A.test a).input z) +
        complexIndependentJet word
          ((mixedRaw T.atlas (symAtlas T.atlas σ) p π sign ⟨d, μ⟩).value r.repG)
          ((A.test a).input z) := hsplit
    _ = foldContrib (derivPiece T slot σ sign ⟨d, μ⟩) (derivBandsAt (p := p) ⟨d, μ⟩) r.repG word
          ((A.test a).input z) := by
        rw [hconst, zero_add]
        exact hfold

/-- The jet of an unreachable derivative label is the mixed fold of its bands. -/
private theorem derivJetAt_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨d, μ⟩)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.lt_succ_iff.mp d.isLt) μ) :
    (L'.raw sign ⟨d, μ⟩).jet word z =
      ((derivBandsAt (p := p) ⟨d, μ⟩).map fun q =>
        bandJetAt T slot σ L Ls sign d μ q word z).sum := by
  by_cases hlevel : d.val ≤ p.val
  · rw [derivBandsAt_empty (x := ⟨d, μ⟩) hlevel, List.map_nil, List.sum_nil]
    exact lowJet_unreach T slot σ L' word hz' hlevel hunreach
  · obtain ⟨r, hx, htag, hfold⟩ := highJet_unreach T slot σ L' word hz' hlevel hunreach
    have hsum := fold_band_sum T slot σ L Ls L' hL (derivBandsAt (p := p) ⟨d, μ⟩)
      (fun q hq => mem_derivBandsAt hq) r htag word hz' hx
    rw [hfold, hsum]

/-- The jet of an unreachable derivative label at a band-label is the sum of its band jets. -/
private theorem derivJet_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz' : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.le_of_lt j.isLt) α) :
    (L'.raw sign ⟨j.castSucc, α⟩).jet word z =
      ((derivBands (p := p) j).map fun q => bandJet T slot σ L Ls sign j α q word z).sum :=
  derivJetAt_unreach T slot σ L Ls L' hL word hz' hunreach

/-- The independent defect of an unreachable derivative label is the sum of the band defects. -/
private theorem deriv_indep_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k))) (m0 : Fin (n + k))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.le_of_lt j.isLt) α) :
    indepDefect (fun w t => (L'.raw sign ⟨j.castSucc, α⟩).jet w t) m0 word z =
      ((derivBands (p := p) j).map fun q =>
        indepDefect (fun w t => bandJet T slot σ L Ls sign j α q w t) m0 word z).sum := by
  have hjet : ∀ w t, t ∈ L'.domain sign ⟨j.castSucc, α⟩ →
      (L'.raw sign ⟨j.castSucc, α⟩).jet w t =
        ((derivBands (p := p) j).map fun q => bandJet T slot σ L Ls sign j α q w t).sum :=
    fun w t ht => derivJet_unreach T slot σ L Ls L' hL w ht hunreach
  have hfun : indepDefect (fun w t => (L'.raw sign ⟨j.castSucc, α⟩).jet w t) m0 word z =
      indepDefect (fun w t => ((derivBands (p := p) j).map fun q =>
        bandJet T slot σ L Ls sign j α q w t).sum) m0 word z := by
    unfold indepDefect
    beta_reduce
    rw [hjet ((m0, true) :: word) z hdom, hjet ((m0, false) :: word) z hdom]
  rw [hfun]
  exact indepDefect_list (derivBands (p := p) j)
    (fun q w t => bandJet T slot σ L Ls sign j α q w t) m0 word z

/-- The path defect of an unreachable derivative label is the sum of the band path defects. -/
private theorem deriv_path_unreach {ι : Type} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    (L : TailEvalOn S₁ T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
    (L' : TailEvalOn S (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hdom : z ∈ L'.domain sign ⟨j.castSucc, α⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hz : z ∈ ((A.test a).geometry.room sign j).domain)
    (hunreach : ¬ Hilbert16.PacketCalculus.reachableRawPrefix T.atlas.tree sign
      (Nat.le_of_lt j.isLt) α) :
    pathDefectFun (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) z =
      ((derivBands (p := p) j).map fun q =>
        pathDefectFun (fun t => bandJet T slot σ L Ls sign j α q word t) z).sum := by
  have hopen := L'.domain_open sign ⟨j.castSucc, α⟩
  have heq : (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) =ᶠ[𝓝 z]
      fun t => ((derivBands (p := p) j).map fun q =>
        bandJet T slot σ L Ls sign j α q word t).sum := by
    filter_upwards [hopen.mem_nhds hdom] with t ht
    exact derivJet_unreach T slot σ L Ls L' hL word ht hunreach
  have hbandDiff : ∀ q ∈ derivBands (p := p) j,
      DifferentiableAt ℝ (fun t => bandJet T slot σ L Ls sign j α q word t) z :=
    fun q hq => bandJet_differentiableAt T slot σ L Ls L' hL hdom hq word hz
  have hagree : pathDefectFun (fun t => (L'.raw sign ⟨j.castSucc, α⟩).jet word t) z =
      pathDefectFun (fun t => ((derivBands (p := p) j).map fun q =>
        bandJet T slot σ L Ls sign j α q word t).sum) z := by
    unfold pathDefectFun
    rw [heq.fderiv_eq]
  rw [hagree]
  exact pathDefect_listSum (derivBands (p := p) j)
    (fun q t => bandJet T slot σ L Ls sign j α q word t) hbandDiff

open Hilbert16.IndependentDerivatives

/-- Independent defects read two extended words. The path defect reads a
derivative on the open domain of the same evaluation, 04-calculus.tex:356–402. -/
private def wordDefect {d : ℕ} (jet : List (ComplexDerivativeSlot d) → ℂ → ℂ)
    (w : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) (z : ℂ) : ℂ :=
  match direction with
  | .independent m0 => indepDefect (n := d) (k := 0) jet m0 w z
  | .path => pathDefectFun (jet w) z

set_option maxHeartbeats 3200000 in
/-- Each live split contributes one term from the tail and one from the
symbol, with their original cutoffs. The exponent is bounded by the fixed
finite fiber list. Choose the common precision above the input join reserves
before applying the two multiplier estimates.
Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:245–268,356–402,407–429. -/
theorem derivLabelBounds_with_source_controls_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq)) :
    ∃ LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L',
      ∀ theta : ℝ,
        TailSourceFactorOutput B TB.toTailLabelBoundsOn theta →
        (∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) →
        TailSourceFactorOutput B LB (theta / 2) := by
  let c : ∀ q : Fin m, p ≤ q → ℝ := fun q h => (TBs q h).constant
  let K : ℝ := TB.constant + symbolConstant c
  let growthC : ℝ := derivLogConstant T slot σ R K
  let lossF : ℝ := TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor)
  let lossO : ℝ := TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset)
  let precList : List ℝ := List.ofFn (fun q : Fin m =>
    if h : p ≤ q then (TBs q h).sourcePrecision else TB.sourcePrecision)
  let sp0 : ℝ := precList.foldr min TB.sourcePrecision
  obtain ⟨rT, hrT, hrT1, joinT⟩ := exists_selected_join_reserve TB.toTailLabelBoundsOn
  choose rS hSspec using fun q hq => exists_selected_join_reserve (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise)
  let joinList : List ℝ := rT :: List.ofFn (fun q : Fin m =>
    if h : p ≤ q then rS q h else 0)
  let Jmax : ℝ := joinList.foldr max 0
  have hsp : 0 < sp0 := by
    refine foldr_min_pos TB.sourcePrecision_positive ?_
    intro a ha
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ha
    by_cases hq : p ≤ q
    · rw [dite_eq_left hq]
      exact (TBs q hq).sourcePrecision_positive
    · rw [dite_eq_right hq]
      exact TB.sourcePrecision_positive
  have hJT : rT ≤ Jmax := le_foldr_max (List.mem_cons_self : rT ∈ joinList)
  have hJS : ∀ q hq, rS q hq ≤ Jmax := by
    intro q hq
    have mem : (if h : p ≤ q then rS q h else 0) ∈ joinList :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨q, rfl⟩)
    rw [dite_eq_left hq] at mem
    exact le_foldr_max mem
  have hJpos : 0 < Jmax := B.joinReserve_positive.trans_le (hrT.trans hJT)
  have hJlt : Jmax < 1 := by
    refine foldr_max_lt zero_lt_one ?_
    intro a ha
    simp only [joinList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hrT1
    · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ha
      by_cases hq : p ≤ q
      · rw [dite_eq_left hq]
        exact (hSspec q hq).2.1
      · rw [dite_eq_right hq]
        exact zero_lt_one
  let rho : ℝ := (1 + Jmax) / 2
  have hrho_pos : 0 < rho := div_pos (by linarith) (by norm_num)
  have hrho_lt : rho < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrho_gt : Jmax < rho := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ rho := by dsimp only [rho]; linarith
  let outJoin := Jmax / rho
  have hout_lt : outJoin < 1 := (div_lt_one hrho_pos).mpr hrho_gt
  have hout : B.joinReserve ≤ outJoin :=
    (hrT.trans hJT).trans ((le_div_iff₀ hrho_pos).mpr
      (mul_le_of_le_one_right hJpos.le hrho_lt.le))
  have hbudget : outJoin * rho = Jmax := div_mul_cancel₀ Jmax hrho_pos.ne'
  choose KL cutLeft payL using fun q hq => (paid q hq).left rho hrho_pos hrho_lt
  choose KR cutRight payR using fun q hq => (paid q hq).right rho hrho_pos hrho_lt
  let sumK := symbolConstant (fun q h => KL q h + KR q h)
  have sumKpos : ∀ q hq, 0 ≤ KL q hq + KR q hq :=
    fun q hq => add_nonneg (payL q hq).1 (payR q hq).1
  let cAdd := lambdaBudget T slot σ R + sumK
  have hc0 : 0 ≤ cAdd := add_nonneg (lambdaBudget_nonneg T slot σ R)
    (symbolConstant_nonneg sumKpos)
  have leftK (q) (h : p ≤ q) : KL q h ≤ sumK :=
    (le_add_of_nonneg_right (payR q h).1).trans (symbolConstant_le sumKpos q h)
  have rightK (q) (h : p ≤ q) : KR q h ≤ sumK :=
    (le_add_of_nonneg_left (payL q h).1).trans (symbolConstant_le sumKpos q h)
  let prefBound : ℝ := K * Real.exp cAdd
  let outC : ℝ := max growthC (max prefBound 1)
  let symCs : List (RateExpression m × ℝ) :=
    symbolComparisons (fun q h => (TBs q h).threshold.comparisons)
  let lossCmps := symbolComparisons (p := p) (fun q h =>
    (cutLeft q h).comparisons ++ (cutRight q h).comparisons)
  have hLossExpressions : ∀ e ∈ lossCmps, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨q, hq, h⟩ := symbolComparisons_expressions he
    rcases List.mem_append.mp h with h | h
    · exact (payL q hq).2.1 e h
    · exact (payR q hq).2.1 e h
  let comps : List (RateExpression m × ℝ) :=
    outputComparisons TB.threshold.comparisons symCs B.threshold.comparisons A.bufferBound
      lossCmps
  let H : RateThreshold m := { comparisons := comps }
  have hgrowLe : growthC ≤ outC := le_max_left _ _
  have hrho1 : rho ≤ 1 := le_of_lt hrho_lt
  have hKexp : K * Real.exp cAdd ≤ outC :=
    le_trans (le_max_left prefBound (1 : ℝ)) (le_max_right growthC _)
  have hKT : TB.constant ≤ K := le_add_of_nonneg_right
    (symbolConstant_nonneg (fun q h => le_of_lt (TBs q h).constant_positive))
  have hprefTe : TB.constant * Real.exp cAdd ≤ outC :=
    (mul_le_mul_of_nonneg_right hKT (le_of_lt (Real.exp_pos _))).trans hKexp
  have hconstS : ∀ q (hq : p ≤ q), 0 ≤ (TBs q hq).constant :=
    fun q hq => le_of_lt (TBs q hq).constant_positive
  have hKS : ∀ q (hq : p ≤ q), (TBs q hq).constant ≤ K :=
    fun q hq => (symbolConstant_le hconstS q hq).trans
      (le_add_of_nonneg_left (le_of_lt TB.constant_positive))
  have hprefSe : ∀ q (hq : p ≤ q), (TBs q hq).constant * Real.exp cAdd ≤ outC :=
    fun q hq => (mul_le_mul_of_nonneg_right (hKS q hq) (le_of_lt (Real.exp_pos _))).trans hKexp
  have hspT : sp0 ≤ TB.sourcePrecision := foldr_min_le_init
  have hspS : ∀ q (hq : p ≤ q), sp0 ≤ (TBs q hq).sourcePrecision := by
    intro q hq
    have hmem : (TBs q hq).sourcePrecision ∈ precList := by
      have hdit : (if h : p ≤ q then (TBs q h).sourcePrecision else TB.sourcePrecision) ∈
          precList := List.mem_ofFn.mpr ⟨q, rfl⟩
      rwa [dite_eq_left hq] at hdit
    exact foldr_min_le_mem hmem
  have hreadyT : ∀ i u, H.Ready (A.test i).path u → TB.threshold.Ready (A.test i).path u :=
    fun i u hr => ready_of_superset (fun e he => outputComparisons_tail he) hr
  have hreadyS : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (TBs q hq).threshold.Ready (A.test i).path u :=
    fun i q hq u hr => ready_of_superset (fun e he =>
      outputComparisons_sym (symbolComparisons_mem hq he)) hr
  have readyL : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (cutLeft q hq).Ready (A.test i).path u :=
    fun _ _ hq _ hr e he => hr e
      (outputComparisons_loss (symbolComparisons_mem hq (List.mem_append_left _ he)))
  have readyR : ∀ i q (hq : p ≤ q) u, H.Ready (A.test i).path u →
      (cutRight q hq).Ready (A.test i).path u :=
    fun _ _ hq _ hr e he => hr e
      (outputComparisons_loss (symbolComparisons_mem hq (List.mem_append_right _ he)))
  let P := tailRequested p π R
  let Rt := tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)
  let Rs := fun q => requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
  have cover : ∀ i sign x (z : ℂ), ((A.test i).onTail P (L' i).room).InWindow H z.re →
      (A.test i).MainDemandAt P sign x z → z ∈ (L' i).domain sign x := by
    intro i sign x z hw used
    exact derivative_cover T slot σ R L Ls L' hD TB TBs i hw.1 (hreadyT i _ hw.2)
      (fun q hq => hreadyS i q hq _ hw.2) used
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (L' i).room
  have oldDemand {i : ι} {s : Bool} {x : PacketLabel m} {z : ℂ}
      (h : ((A.test i).onTail P (L' i).room).MainDemandAt P s x z) :
      (A.test i).MainDemandAt P s x z := PacketTest.mainDemandAt_mono (orig i) h
  let track (θ : ℝ) := TailSourceFactorOutput B TB.toTailLabelBoundsOn θ ∧
    ∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) θ
  let countList : List ℕ := TB.sourceCount :: List.ofFn (fun q : Fin m =>
    if h : p ≤ q then (TBs q h).sourceCount else 0)
  let nSrc : ℕ := countList.foldr Nat.max 0
  have hSrcT : TB.sourceCount ≤ nSrc :=
    le_foldr_nat_max_mem (List.mem_cons_self : TB.sourceCount ∈ countList)
  have hSrcS : ∀ q (hq : p ≤ q), (TBs q hq).sourceCount ≤ nSrc := by
    intro q hq
    have hdit : (if h : p ≤ q then (TBs q h).sourceCount else 0) ∈ countList :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨q, rfl⟩)
    rw [dite_eq_left hq] at hdit
    exact le_foldr_nat_max_mem hdit
  let nSplit : ℕ := 2 ^ (R.derivatives.sup List.length)
  have hSplit : ∀ w ∈ R.derivatives, (wordSplits w).length ≤ nSplit := by
    intro w hw
    rw [wordSplits_card]
    exact Nat.pow_le_pow_right (by decide : (1 : ℕ) ≤ 2)
      (Finset.le_sup (f := List.length) hw)
  let nFiber : ℕ := (tailGrowthLabels P).sup (fun lab =>
    (Finset.univ : Finset (Fin m)).sup (fun q =>
      (mixedFiber T.atlas (symAtlas T.atlas σ) p π q lab.1 lab.2.1 lab.2.2).card))
  let nPair := nSplit * (nSrc + nSrc)
  let nBand := nFiber * nPair
  let sourceBound := nSrc + m * nBand
  have contributions : ∀ i sign (j : Fin m) (α : Space j.val),
      P.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ P.derivatives, ∀ direction,
      DerivativeTerms B i sign j H (rho * sp0) outC outJoin track
        (((A.test i).onTail P (L' i).room).mainRegion P H sign j α) sourceBound
        (liftedDefect ((L' i).raw sign ⟨j.castSucc, α⟩) word direction) := by
    intro i sign j α ha word hw dir
    let D := ((A.test i).onTail P (L' i).room).mainRegion P H sign j α
    let terms := DerivativeTerms B i sign j H (rho * sp0) outC outJoin track D
    let sym := fun q h => Ls i q h
    let oneBand := fun q => wordDefect
      (fun w z => bandJet T slot σ (L i) sym sign j α q w z) word dir
    have dom (z) (hz : z ∈ D) := cover i sign ⟨j.castSucc, α⟩ z hz.1.2 (oldDemand hz.2)
    have bands : ∀ q ∈ derivBands (p := p) j, terms nBand (oneBand q) := by
      intro q hqj
      obtain ⟨hq, hl⟩ := mem_derivBands hqj
      let J := RawProductIndex (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc α
      let pair := fun pr : J => wordDefect
        (fun w z => pairLeibniz T slot σ (sign := sign) (L i) sym hq hl pr.val.1 pr.val.2 w z)
        word dir
      have perPair : ∀ pr : J, terms nPair (pair pr) := by
        intro pr
        let a := pr.val.1
        let b' := pr.val.2
        have hpr : (a,b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α :=
          pr.property
        by_cases live : UnderPrefix p π ⟨j.castSucc, a⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, b'⟩
        · have occL := deriv_left_occurrence (x := ⟨j.castSucc, α⟩) (pr := (a,b')) (π := π)
            T.atlas (symAtlas T.atlas σ) slot R hq hl hpr live.1
          have occR := deriv_right_occurrence (x := ⟨j.castSucc, α⟩) (pr := (a,b')) (π := π)
            T.atlas (symAtlas T.atlas σ) R hq hl hpr live.2
          have dL : D ⊆ ((A.test i).onTail Rt (L i).room).mainRegion Rt TB.threshold sign j a :=
            fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyT i _ hz.1.2.2⟩, occL.main hz.2⟩
          have dR : D ⊆ ((A.test i).onTail (Rs q) (Ls i q hq).room).mainRegion (Rs q)
              (TBs q hq).threshold sign j b' :=
            fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyS i q hq _ hz.1.2.2⟩, occR.main hz.2⟩
          let lam : ℂ := a ⟨q.val, hl⟩
          have high : p.val < j.castSucc.val := lt_of_le_of_lt (Fin.le_def.mp hq) hl
          have haR : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ tailGrowthLabels R :=
            mem_tailGrowthLabels ((deriv_above_root (x := ⟨j.castSucc, α⟩) high).requested ha)
          have hlam : logPlusNorm lam ≤ lambdaBudget T slot σ R :=
            logPlusNorm_of_abs_le (zero_le_one.trans (extra_one_le T slot σ R))
              (coord_abs_le_extra T slot σ R haR (a,b') hpr ⟨q.val, hl⟩)
          let left := (L i).raw sign ⟨j.castSucc, a⟩
          let right := (Ls i q hq).raw sign ⟨j.castSucc, b'⟩
          let split := fun uv : List (ComplexDerivativeSlot (n+k)) ×
              List (ComplexDerivativeSlot (n+k)) => fun z : ℂ =>
            (lam * right.jet uv.2 z) * liftedDefect left uv.1 dir z +
            (lam * left.jet uv.1 z) * liftedDefect right uv.2 dir z
          have perSplit : ∀ uv ∈ wordSplits word, terms (nSrc + nSrc) (split uv) := by
            intro uv huv
            obtain ⟨hu, hv⟩ := wordSplits_sublist word uv huv
            have hwL := sub_derivative_tail T slot σ R hw hu
            have hwR := sub_derivative_symbol (q := q) T slot σ R hw hv
            have used : ∀ z ∈ D, DerivativeJetAt A T.atlas (symAtlas T.atlas σ) p π q P
                i sign j a b' uv.1 uv.2 z :=
              fun _ hz => ⟨α, word, (oldDemand hz.2), hw, hl, hpr, live.1, live.2, huv⟩
            have tL : terms TB.sourceCount
                (fun z => (lam * right.jet uv.2 z) * liftedDefect left uv.1 dir z) := by
              refine DerivativeTerms.multiplied TB.toTailLabelBoundsOn (occL.requested ha)
                uv.1 hwL dir dL (fun z => lam * right.jet uv.2 z) hhalf hrho1
                (mul_le_mul_of_nonneg_left hspT hrho_pos.le) hprefTe ?_
                (hreadyT i) (fun _ h => h.1) (hJT.trans_eq hbudget.symm) joinT
              intro idx
              exact derivative_weighted_bound
                ((payL q hq).2.2 i sign j a (occL.requested ha) uv.1 hwL dir idx b' uv.2 hwR
                  D dL dR (fun _ hz => readyL i q hq _ hz.1.2.2) used)
                (add_le_add hlam (leftK q hq))
            have tR : terms (TBs q hq).sourceCount
                (fun z => (lam * left.jet uv.1 z) * liftedDefect right uv.2 dir z) := by
              refine DerivativeTerms.multiplied (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise)
                (occR.requested ha) uv.2 hwR dir dR (fun z => lam * left.jet uv.1 z) hhalf hrho1
                (mul_le_mul_of_nonneg_left (hspS q hq) hrho_pos.le) (hprefSe q hq) ?_
                (hreadyS i q hq) (fun _ h => (h.2 q hq).derivativeLabels)
                ((hJS q hq).trans_eq hbudget.symm) (hSspec q hq).2.2
              intro idx
              exact derivative_weighted_bound
                ((payR q hq).2.2 i sign j b' (occR.requested ha) uv.2 hwR dir idx a uv.1 hwL
                  D dR dL (fun _ hz => readyR i q hq _ hz.1.2.2) used)
                (add_le_add hlam (rightK q hq))
            exact DerivativeTerms.add (DerivativeTerms.mono tL hSrcT)
              (DerivativeTerms.mono tR (hSrcS q hq))
          have hlist := DerivativeTerms.list (wordSplits word) split perSplit
          refine DerivativeTerms.congr (hlist.mono (Nat.mul_le_mul_right _ (hSplit word hw))) ?_
          intro z hz
          have eq := pair_split_sum T slot σ (L i) sym (L' i) (hL i)
            sign j α q hq hl a b' hpr live (dom z hz) word dir ((orig i sign j .band hz.1.1).1)
          cases dir <;> exact eq.symm
        · apply DerivativeTerms.zero
          intro z _
          cases dir with
          | independent m0 =>
            exact pair_indep_dead T slot σ (sign := sign) (L i) sym hq hl a b' live m0 word z
          | path => exact pair_path_dead T slot σ (sign := sign) (L i) sym hq hl a b' live word z
      have card : Fintype.card J ≤ nFiber := by
        have e : Fintype.card J =
            (mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α).card :=
          Fintype.card_coe _
        rw [e]
        exact le_trans (Finset.le_sup (f := fun q : Fin m =>
          (mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α).card)
          (Finset.mem_univ q))
          (Finset.le_sup (f := fun lab : Bool × PacketLabel m =>
            (Finset.univ : Finset (Fin m)).sup (fun q =>
              (mixedFiber T.atlas (symAtlas T.atlas σ) p π q lab.1 lab.2.1 lab.2.2).card))
            (mem_tailGrowthLabels ha))
      refine DerivativeTerms.congr ((DerivativeTerms.sum pair perPair).mono
        (Nat.mul_le_mul_right _ card)) ?_
      intro z hz
      cases dir with
      | independent m0 =>
        exact band_indep_eq T slot σ (sign := sign) (α := α) (L i) sym hq hl m0 word z
      | path =>
        exact band_path_eq T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) hq hl word ((orig i sign j .band hz.1.1).1)
    have mixed := (DerivativeTerms.list (derivBands (p := p) j) oneBand bands).mono
      (Nat.mul_le_mul_right nBand (derivBands_length_nat (p := p) j))
    by_cases reach : reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt j.isLt) α
    · have occ := deriv_direct_occurrence (p := p) (π := π) (x := ⟨j.castSucc, α⟩)
        (sign := sign) T.atlas (symAtlas T.atlas σ) slot R
      have dT : D ⊆ ((A.test i).onTail Rt (L i).room).mainRegion Rt TB.threshold sign j α :=
        fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hreadyT i _ hz.1.2.2⟩, occ.main hz.2⟩
      have direct : terms TB.sourceCount (fun z =>
          1 * liftedDefect ((L i).raw sign ⟨j.castSucc, α⟩) (word ++ [slot]) dir z) := by
        refine DerivativeTerms.multiplied TB.toTailLabelBoundsOn (occ.requested ha)
          (word ++ [slot]) (slot_derivative_mem T slot σ R hw) dir dT (fun _ => 1)
          hhalf hrho1 (mul_le_mul_of_nonneg_left hspT hrho_pos.le) hprefTe ?_
          (hreadyT i) (fun _ h => h.1) (hJT.trans_eq hbudget.symm) joinT
        intro idx z hz hr hv
        let s := sourceOnUse D ((TB.sources i sign j α (occ.requested ha)
          (word ++ [slot]) (slot_derivative_mem T slot σ R hw) dir).source idx)
        have hnon := add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hrho1)
          s.precision_positive.le) (s.cost_positive z hz hr hv).le) hc0
        exact (show logPlusNorm (1 : ℂ) = 0 by simp [logPlusNorm]).le.trans hnon
      refine DerivativeTerms.congr (DerivativeTerms.add (DerivativeTerms.mono direct hSrcT) mixed) ?_
      intro z hz
      rw [one_mul]
      cases dir with
      | independent m0 =>
        rw [lifted_eq_indep, lifted_eq_indep]
        have e := deriv_indep_eq T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word m0 ((orig i sign j .band hz.1.1).1) reach
        rw [slot_indep_shift] at e
        exact e
      | path =>
        rw [lifted_eq_path, lifted_eq_path]
        exact deriv_path_eq T slot σ (L i) sym (L' i) (hL i) (dom z hz) word ((orig i sign j .band hz.1.1).1) reach
    · refine DerivativeTerms.congr (mixed.mono (Nat.le_add_left _ _)) ?_
      intro z hz
      cases dir with
      | independent m0 =>
        rw [lifted_eq_indep]
        exact deriv_indep_unreach T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word m0 ((orig i sign j .band hz.1.1).1) reach
      | path =>
        rw [lifted_eq_path]
        exact deriv_path_unreach T slot σ (L i) sym (L' i) (hL i)
          (dom z hz) word ((orig i sign j .band hz.1.1).1) reach
  unfold DerivativeTerms at contributions
  choose count item spec using contributions
  let sources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (ha : P.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ P.derivatives)
      (direction : DefectDirection (n+k)) : TailSourcesOn (L' i) sign j α word direction H :=
    { count := count i sign j α ha word hw direction
      cutoff := fun q => (item i sign j α ha word hw direction q).cutoff
      source := fun q => (item i sign j α ha word hw direction q).source
      domain := fun z hz => cover i sign _ z hz.1.2 (oldDemand hz.2)
      exact_sum := (spec i sign j α ha word hw direction).2.2
      root_count := (spec i sign j α ha word hw direction).2.1 }
  let LB : TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L' := {
    constant := outC
    constant_positive := lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_right prefBound (1 : ℝ)) (le_max_right growthC _))
    threshold := H
    threshold_expressions := by
      intro e he
      change e ∈ comps at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · rcases List.mem_append.mp he with he | he
            · exact TB.threshold_expressions e he
            · obtain ⟨q, hq, heq⟩ := symbolComparisons_expressions he
              exact (TBs q hq).threshold_expressions e heq
          · exact B.threshold_expressions e he
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
          obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
          exact ⟨t, ht, ht1.symm⟩
      · exact hLossExpressions e he
    threshold_base := fun e he => outputComparisons_packet he
    cap_control := TB.cap_control
    coverage := cover
    growth := by
      intro i sign j α word hword z point
      have hz := point.1.1
      have hr := point.1.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .band hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_below_log_le T slot σ R L Ls L' hL TB TBs i word hword
        (orig i sign j .band hz)
        (oldDemand point.2) (cover i sign _ z point.1.2 (oldDemand point.2))
        (((A.test i).onTail P (L' i).room).cut_lt_re_of_mem_room hz.1) (hreadyT i _ hr)
        (fun q hq => hreadyS i q hq _ hr) hscale
      have hEnt : 0 ≤ (A.test i).path.enteringExceptional j :=
        enteringExceptional_nonneg (A.test i).path j
      exact hjet.trans (scaled_pair_le hgrowLe (le_trans zero_le_one hscale) hEnt)
    side_growth := by
      intro i sign j α word hword z point ha
      have hz := point.1
      have hr := point.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .fringe hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_scale_log_le T slot σ R L Ls L' hL TB TBs i word hword ha
        (cover i sign _ z point.2 ha)
        (fun β v hv use => TB.side_growth i sign j β v hv z
          ⟨hz, point.2.1, hreadyT i _ hr⟩ use)
        (fun q hq β v hv use => (TBs q hq).side_growth i sign j β v hv z
          ⟨hz, point.2.1, hreadyS i q hq _ hr⟩ use) hscale
      exact hjet.trans (mul_le_mul_of_nonneg_right hgrowLe (le_trans zero_le_one hscale))
    safe_columns := by
      intro i u col sign j α word hword z point column
      have hz := point.1.1
      have hr := point.1.2.2
      have hscale := scale_of_floor (H := H) (G := (A.test i).geometry)
        (sign := sign) (j := j) (z := z) (orig i sign j .band hz).1 (A.buffer_bound i)
        (outputComparisons_floor TB.threshold.comparisons symCs B.threshold.comparisons
          A.bufferBound j) hr
      have hjet := output_scale_log_le T slot σ R L Ls L' hL TB TBs i word hword (oldDemand point.2)
        (cover i sign _ z point.1.2 (oldDemand point.2))
        (fun β v hv use => TB.safe_columns i u col sign j β v hv z
          ⟨⟨hz, point.1.2.1, hreadyT i _ hr⟩,
            (A.test i).mainDemandAt_onTail (L i).room (side := sign) (j := j) hz.1 use⟩ column)
        (fun q hq β v hv use => (paid q hq).pointwise.safe_columns i u col sign j β v hv z
          ⟨⟨hz, point.1.2.1, hreadyS i q hq _ hr⟩,
            (A.test i).mainDemandAt_onTail (Ls i q hq).room (side := sign) (j := j) hz.1 use⟩ column) hscale
      exact hjet.trans (mul_le_mul_of_nonneg_right hgrowLe (le_trans zero_le_one hscale))
    sourceCount := sourceBound
    sourcePrecision := rho * sp0
    sourcePrecision_positive := mul_pos hrho_pos hsp
    sources := sources
    source_count := fun i sign j α ha w hw dir => (spec i sign j α ha w hw dir).1
    source_precision := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).precision
    source_prefactor := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).prefactor
    source_cost := fun i sign j α ha w hw dir q => (item i sign j α ha w hw dir q).costLower
    lossFactor := derivLogCoeff T slot σ R *
      (TB.lossFactor + symbolConstant (fun q h => (TBs q h).lossFactor))
    lossFactor_nonnegative := mul_nonneg (derivLogCoeff_nonneg T slot σ R)
      (add_nonneg TB.lossFactor_nonnegative
        (symbolConstant_nonneg (fun q h => (TBs q h).lossFactor_nonnegative)))
    lossOffset := derivLogAdd T slot σ R + derivLogCoeff T slot σ R *
      (TB.lossOffset + symbolConstant (fun q h => (TBs q h).lossOffset))
    lossOffset_nonnegative := add_nonneg (derivLogAdd_nonneg T slot σ R)
      (mul_nonneg (derivLogCoeff_nonneg T slot σ R)
        (add_nonneg TB.lossOffset_nonnegative
          (symbolConstant_nonneg (fun q h => (TBs q h).lossOffset_nonnegative))))
    losses := by
      intro eta c hEta hc i sign j z U hz hctrl hScales sign' α hα word hword hz'
      exact output_loss_log_le T slot σ R L Ls L' hL TB TBs (fun q h => (paid q h).pointwise)
        eta c hEta hc i sign j z U hz ⟨hctrl, hScales⟩ hα word hword hz'
    join_losses := by
      intro eta c hEta hc i j z hjoin sign l α hl hα word hword hroom hz'
      exact output_join_loss_log_le T slot σ R L Ls L' hL TB TBs (fun q h => (paid q h).pointwise)
        eta c hEta hc i j z hjoin hl hα word hword hroom hz'
  }
  refine ⟨LB, ?_⟩
  intro theta hT hS
  have hmin : ∀ xs : List ℝ, (∀ x ∈ xs, theta * B.sourcePrecision ≤ x) →
      theta * B.sourcePrecision ≤ xs.foldr min TB.sourcePrecision := by
    intro xs hx
    induction xs with
    | nil => exact hT.common_precision
    | cons x xs ih =>
      exact le_min (hx x List.mem_cons_self)
        (ih (fun y hy => hx y (List.mem_cons_of_mem x hy)))
  have hcommon : theta * B.sourcePrecision ≤ sp0 := by
    apply hmin precList
    intro x hx
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx
    split_ifs with hq
    · exact (hS q hq).common_precision
    · exact hT.common_precision
  refine {
    factor_nonnegative := div_nonneg hT.factor_nonnegative (by norm_num)
    common_precision := ?_
    reserve_dominates := ⟨outJoin, hout, hout_lt, ?_⟩
    sources_retained := ?_ }
  · change (theta / 2) * B.sourcePrecision ≤ rho * sp0
    calc
      (theta / 2) * B.sourcePrecision = (1 / 2 : ℝ) * (theta * B.sourcePrecision) := by ring
      _ ≤ (1 / 2 : ℝ) * sp0 := mul_le_mul_of_nonneg_left hcommon (by norm_num)
      _ ≤ rho * sp0 := mul_le_mul_of_nonneg_right hhalf hsp.le
  · intro i sign j α ha w hw dir q node hm
    obtain ⟨a, hidx, hi, hs, hb, act, margin⟩ :=
      (item i sign j α ha w hw dir q).join theta ⟨hT, hS⟩ node hm
    exact ⟨a, hidx, hi, hs, hb, fun z hz => act z hz.2, margin⟩
  · intro i sign j α ha w hw dir q
    obtain ⟨a, hi, hs, hb, hm, hc, hp, hl, act⟩ :=
      (item i sign j α ha w hw dir q).retained theta ⟨hT, hS⟩
    exact ⟨a, hi, hs, hb, hm, hc, hp, hl, fun z hz => act z hz.2⟩

/-- Label bounds on the selected domain with the two multiplier estimates
at each live split, 03-separation.tex:174–205 and 04-calculus.tex:356–402,407–429. -/
theorem derivLabelBounds_exists (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (hD : ∀ a, DerivEvalDomains π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a))
    (TB : TailBoundsOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A E B L)
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A E B (fun a => Ls a q h))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q (tailRequested p π R)
      TB.toTailLabelBoundsOn (TBs q hq)) :
    Nonempty (TailLabelBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B L') := by
  obtain ⟨LB, _⟩ := derivLabelBounds_with_source_controls_exists T slot σ R A E B L Ls L' hL hD TB TBs paid
  exact ⟨LB⟩

/-- At one point the jet of a derivative raw is at most a multiple of the scale when the slot jet of the tail raw and the jets of
the factors of its mixed fibers are; the multiple depends only on the request and the bound of the factors.
Source: 04-calculus.tex:95–127,356–402. -/
theorem exists_derivJet_point_bound (R : PacketRequest m n k b) (K : ℝ) : ∃ K' : ℝ,
    ∀ {ι : Type} {W : PacketRequest m n k b} {A : ControlledPacketTests F b W ι} {a : ι} {E : PacketEvaluation C (A.test a)}
      {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
      (L : TailEvalOn S₁ T.atlas E) (Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E)
      (L' : TailEvalOn S (derivAtlas T slot σ) E), DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L' →
      ∀ {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}, (tailRequested p π R).RequestedMainLabel sign ⟨d, μ⟩ →
      ∀ word ∈ R.derivatives, ∀ {z : ℂ}, z ∈ L'.domain sign ⟨d, μ⟩ → ∀ s : ℝ, 0 ≤ K → 1 ≤ s →
      logPlusNorm ((L.raw sign ⟨d, μ⟩).jet (word ++ [slot]) z) ≤ K * s →
      (∀ (q : Fin m) (hq : p ≤ q), q.val < d.val → ∀ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign d μ,
        UnderPrefix p π ⟨d, pr.1⟩ → UnderPrefix q 0 ⟨d, pr.2⟩ → ∀ v : List (ComplexDerivativeSlot (n + k)), List.Sublist v word →
          logPlusNorm ((L.raw sign ⟨d, pr.1⟩).jet v z) ≤ K * s ∧
            logPlusNorm (((Ls q hq).raw sign ⟨d, pr.2⟩).jet v z) ≤ K * s) →
      logPlusNorm ((L'.raw sign ⟨d, μ⟩).jet word z) ≤ K' * s := by
  refine ⟨derivLogConstant T slot σ R K, ?_⟩
  intro ι W A a E S₁ S S₂ L Ls L' hL sign d μ hα word hword z hz s hK hs hslot hfactors
  have h := derivJet_log_le T slot σ R L Ls L' hL hα word hword hz K s 0 hK hs le_rfl (by simpa using hslot)
    (fun q hq hql pr hpr hU1 hU2 v hv => by simpa using (hfactors q hq hql pr hpr hU1 hU2 v hv).1)
    (fun q hq hql pr hpr hU1 hU2 v hv => by simpa using (hfactors q hq hql pr hpr hU1 hU2 v hv).2)
  simpa using h

#print axioms derivLabelBounds_with_source_controls_exists
#print axioms derivLabelBounds_exists

end

end Hilbert16.OwningSymbols
