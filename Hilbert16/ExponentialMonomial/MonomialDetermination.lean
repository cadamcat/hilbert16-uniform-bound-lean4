import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.ConstantBackgroundDefect
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.BoundaryRateLower
import Hilbert16.ExponentialMonomial.Pending.CappedRateLower
import Hilbert16.ExponentialMonomial.Pending.DependentRateLower
import Hilbert16.ExponentialMonomial.Pending.DependentRateNonneg
import Hilbert16.ExponentialMonomial.Pending.FlagBackgroundBounded
import Hilbert16.ExponentialMonomial.Pending.RateFloorSqueeze
import Hilbert16.ExponentialMonomial.Pending.UncappedRateLower
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.Construction
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.ConstructionPackage
import Hilbert16.FlagPaths.Estimates
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-!
# Synthetic band determinations from flag path data

Backgrounds lift the path reference backgrounds and logarithms extend the
free logarithms by the exact triangular completion over strictly later
nodes. Triangularity makes the later-node recursion well-founded; fuel
carries the descent so all unfolding is structural. No atlas
representatives are used: these determinations precede rooms, and the
evaluation identities will be met where actual values match them.
Source: 02-flags.tex:23–34; 04-calculus.tex:141–173.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Hilbert16.FlagPaths
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k}

/-- Later-node triangular completion with fuel: free nodes read the free
logarithm, other nodes add the finite later-node exponential correction
to the background factor. -/
def detLogFuel (P : FreePath F) : ℕ → Fin m → ℂ → ℂ
  | 0, i, z =>
    if h : ∃ l, F.freeNode l = i then P.freeLog z (Classical.choose h)
    else ((P.referenceBackground z.re i : ℝ) : ℂ)
  | n + 1, i, z =>
    if h : ∃ l, F.freeNode l = i then P.freeLog z (Classical.choose h)
    else (∑ j ∈ Finset.univ.filter (fun j => decide (i < j)),
        (F.coefficient i j : ℂ) * Complex.exp (detLogFuel P n j z))
      + ((P.referenceBackground z.re i : ℝ) : ℂ)

/-- Free nodes read the free logarithm at every fuel level. -/
theorem detLogFuel_free (P : FreePath F) (n : ℕ) (l : Fin k) (z : ℂ) :
    detLogFuel P n (F.freeNode l) z = P.freeLog z l := by
  cases n with
  | zero =>
    simp only [detLogFuel]
    split_ifs with h
    · have e := Classical.choose_spec h
      have : Classical.choose h = l := F.freeNode.injective e
      rw [this]
    · exact absurd ⟨l, rfl⟩ h
  | succ n =>
    simp only [detLogFuel]
    split_ifs with h
    · have e := Classical.choose_spec h
      have : Classical.choose h = l := F.freeNode.injective e
      rw [this]
    · exact absurd ⟨l, rfl⟩ h

/-- Background factor used at every fuel level. -/
theorem detLogFuel_background (P : FreePath F) (l : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ((P.referenceBackground z.re l : ℝ) : ℂ))
      P.domain := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => P.referenceBackground z.re l) :=
    (((ContinuousLinearMap.proj l : Space m →L[ℝ] ℝ).contDiff.comp
      P.referenceBackground_smooth).comp Complex.reCLM.contDiff)
  exact (Complex.ofRealCLM.contDiff.comp hre).contDiffOn

/-- Fuel logarithms are smooth on the path domain at every fuel level. -/
theorem detLogFuel_smooth (P : FreePath F) :
    ∀ (n : ℕ) (i : Fin m),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => detLogFuel P n i z) P.domain := by
  have hfree : ContDiffOn ℝ (⊤ : ℕ∞) P.freeLog P.domain :=
    (P.freeLog_analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  intro n
  induction n with
  | zero =>
    intro i
    simp only [detLogFuel]
    split_ifs with h
    · exact (((ContinuousLinearMap.proj (Classical.choose h) :
          ComplexSpace k →L[ℝ] ℂ).contDiff.contDiffOn).comp hfree
        (Set.mapsTo_univ _ _))
    · exact detLogFuel_background P i
  | succ n IH =>
    intro i
    simp only [detLogFuel]
    split_ifs with h
    · exact (((ContinuousLinearMap.proj (Classical.choose h) :
          ComplexSpace k →L[ℝ] ℂ).contDiff.contDiffOn).comp hfree
        (Set.mapsTo_univ _ _))
    · exact (ContDiffOn.sum (fun j _ =>
        ContDiffOn.mul contDiffOn_const
          (ContDiffOn.cexp (IH j)))).add (detLogFuel_background P i)

/-- Extra fuel does not change logarithms once fuel covers the depth. -/
theorem detLogFuel_stable (P : FreePath F) :
    ∀ (n : ℕ) (i : Fin m), m - i.val ≤ n → ∀ z : ℂ,
      detLogFuel P (n + 1) i z = detLogFuel P n i z := by
  intro n
  induction n with
  | zero =>
    intro i hi z
    have hlt : i.val < m := i.isLt
    omega
  | succ n IH =>
    intro i hi z
    show (if h : ∃ l, F.freeNode l = i then P.freeLog z (Classical.choose h)
        else (∑ j ∈ Finset.univ.filter (fun j => decide (i < j)),
          (F.coefficient i j : ℂ) * Complex.exp (detLogFuel P (n + 1) j z))
        + ((P.referenceBackground z.re i : ℝ) : ℂ))
      = (if h : ∃ l, F.freeNode l = i then P.freeLog z (Classical.choose h)
        else (∑ j ∈ Finset.univ.filter (fun j => decide (i < j)),
          (F.coefficient i j : ℂ) * Complex.exp (detLogFuel P n j z))
        + ((P.referenceBackground z.re i : ℝ) : ℂ))
    split_ifs with h
    · rfl
    · have hmem : ∀ j : Fin m, j ∈ Finset.univ.filter (fun j => decide (i < j)) →
          m - j.val ≤ n := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq] at hj
        have hlt : i.val < j.val := hj
        have hiL : i.val < m := i.isLt
        have hjL : j.val < m := j.isLt
        omega
      rw [Finset.sum_congr rfl (fun j hj => by rw [IH j (hmem j hj) z])]

/-- Iterated real jets kill constant functions at positive orders. -/
theorem realJet_const_zero (c : ℂ) :
    ∀ (a : ℕ), 0 < a → (deriv^[a]) (fun _ : ℝ => c) = (fun _ => 0) := by
  have key : ∀ (k : ℕ) (c : ℂ), ((deriv^[k + 1]) (fun _ : ℝ => c)) = (fun _ => 0) := by
    intro k
    induction k with
    | zero =>
      intro c
      funext u
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      exact deriv_const _ _
    | succ k IH =>
      intro c
      funext u
      nth_rewrite 1 [Function.iterate_succ_apply]
      have hder0 : (deriv (fun _ : ℝ => c)) = (fun _ => 0) :=
        funext (fun u => deriv_const _ _)
      rw [hder0]
      exact congrFun (IH 0) u
  intro a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt ha)
  simpa only [Nat.succ_eq_add_one] using key k c

/-- Background controls for constant reference backgrounds: value and
reference are the constant background value, so Taylor comparison and
jet bounds are exact vanishings (the `0 < a` jets) or the constant
itself (order zero, absorbed in the constant).
Source: 03-separation.tex:91–112. -/
theorem constBackgroundControl (r : ℝ) (N : ℕ) :
    ∃ (bg : ControlledBackground N),
      (∀ z, bg.value z = ((r : ℝ) : ℂ))
      ∧ bg.reference = (fun _ => ((r : ℝ) : ℂ))
      ∧ bg.constant = ‖((r : ℝ) : ℂ)‖ + 1
      ∧ bg.domain = Set.univ := by
  have hjet0 : ∀ (c : ℂ) (a : ℕ), 0 < a → ∀ u : ℝ,
      realJet a (fun _ : ℝ => c) u = 0 := by
    intro c a ha u
    have h := congrFun (realJet_const_zero c a ha) u
    simpa only [realJet] using h
  have htay : ∀ (c : ℂ) (u v : ℝ),
      realTaylor N (fun _ => c) u v = c := by
    intro c u v
    show ∑ h ∈ Finset.range (N + 1),
      (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h (fun _ => c) u
      = c
    have h0 : ∀ b ∈ Finset.range (N + 1), b ≠ 0 →
        (Complex.I * (v : ℂ)) ^ b / (b.factorial : ℂ) * realJet b (fun _ => c) u
          = 0 := by
      intro b _ hb
      rw [hjet0 c b (Nat.pos_of_ne_zero hb) u, mul_zero]
    have hf0 : (Complex.I * (v : ℂ)) ^ 0 / ((Nat.factorial 0 : ℕ) : ℂ) *
        realJet 0 (fun _ => c) u = c := by
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        realJet, Function.iterate_zero, id_eq]
    exact (Finset.sum_eq_single 0 h0
      (fun hcon => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hcon)).trans hf0
  let hbg : ControlledBackground N :=
    { domain := Set.univ,
      domain_open := isOpen_univ,
      reference := fun _ => ((r : ℝ) : ℂ),
      value := fun _ => ((r : ℝ) : ℂ),
      smooth := contDiffOn_const,
      reference_smooth := contDiff_const,
      constant := ‖((r : ℝ) : ℂ)‖ + 1,
      constant_positive := by positivity,
      comparison := by
        intro a ha u v _
        have eT : realTaylor N (fun _ => ((r : ℝ) : ℂ)) u = (fun _ => ((r : ℝ) : ℂ)) := funext (htay _ u)
        rw [eT]
        by_cases ha0 : a = 0
        · subst ha0
          rw [sub_self, norm_zero]
          positivity
        · have h1 : realJet a (fun _ : ℝ => ((r : ℝ) : ℂ)) v = 0 :=
            hjet0 _ a (Nat.pos_of_ne_zero ha0) v
          rw [h1, sub_self, norm_zero]
          positivity
      real_jet_bound := by
        intro a _ u _
        by_cases ha0 : a = 0
        · subst ha0
          show ‖((r : ℝ) : ℂ)‖ ≤ ‖((r : ℝ) : ℂ)‖ + 1
          exact le_add_of_nonneg_right zero_le_one
        · rw [hjet0 _ a (Nat.pos_of_ne_zero ha0) u, norm_zero]
          positivity }
  refine ⟨hbg, fun _ => rfl, rfl, rfl, rfl⟩


/-- Background family over flag paths at flag background constants.
Each background control is the constant one at the flag background value;
`background_constant` of the flag paths and the determination background
form identify these with path and determination backgrounds at assembly.
Source: 03-separation.tex:91-112. -/
theorem flagVariationBackground {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ (bg : ∀ q, Bool → Fin m → Fin m → ControlledBackground N),
      ∀ q sign j l,
        (∀ z, (bg q sign j l).value z = (((A.background (X.subsequence q) l : ℝ)) : ℂ))
        ∧ (bg q sign j l).reference = (fun _ => (((A.background (X.subsequence q) l : ℝ)) : ℂ))
        ∧ (bg q sign j l).constant = ‖(((A.background (X.subsequence q) l : ℝ)) : ℂ)‖ + 1
        ∧ (bg q sign j l).domain = Set.univ := by
  choose bg hv hr hc hd using
    fun q _ _ l => constBackgroundControl ((A.background (X.subsequence q)) l) N
  exact ⟨bg, fun q sign j l => ⟨hv q sign j l, hr q sign j l, hc q sign j l, hd q sign j l⟩⟩

/-- Controlled variations over flag paths: paths and backsteps from the
flag data, synthetic determinations, backgrounds constant at flag values
with uniform constant from the boundedness hypothesis and range
inclusions as hypothesis. -/
def displayedVariations {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) (N : ℕ)
    (D : ∀ q, Bool → Fin m → BandDetermination (X.path q))
    (hD : ∀ q sign j l z, (D q sign j).background z l
      = (((X.path q).referenceBackground z.re l : ℝ) : ℂ))
    (hDdom : ∀ q sign j, (D q sign j).domain = (X.path q).domain)
    (M : Fin m → ℝ) (hM : ∀ l q,
      ‖(((A.background (X.subsequence q) l : ℝ)) : ℂ)‖ ≤ M l)
    (hdom : ∀ (q : ℕ) (j : Fin m),
      angularRange (X.path q) j 4 ((X.path q).anchor - B) ⊆ (X.path q).domain)
    (bg : ∀ q, Bool → Fin m → Fin m → ControlledBackground N)
    (hbg : ∀ q sign j l,
      (∀ z, (bg q sign j l).value z = (((A.background (X.subsequence q) l : ℝ)) : ℂ))
      ∧ (bg q sign j l).reference = (fun _ => (((A.background (X.subsequence q) l : ℝ)) : ℂ))
      ∧ (bg q sign j l).constant = ‖(((A.background (X.subsequence q) l : ℝ)) : ℂ)‖ + 1
      ∧ (bg q sign j l).domain = Set.univ) :
    ControlledPathVariations X N := by
  have hV : ControlledPathVariations X N :=
    { path := X.path,
      same_free := fun _ => rfl,
      same_anchor := fun _ => rfl,
      same_exceptional := fun _ => rfl,
      backstep := fun q => X.backstep q,
      width := 4,
      width_large := le_rfl,
      constant := (∑ j, (|M j| + 1)) + 1,
      constant_positive := by
        have hnn : 0 ≤ ∑ j : Fin m, (|M j| + 1) :=
          Finset.sum_nonneg (fun j _ => by positivity)
        linarith,
      determination := D,
      background := bg,
      first := 0,
      path_domain := fun q _ => hdom q,
      domain := by
        intro q _ sign j
        rw [hDdom q sign j]
        exact hdom q j,
      background_domain := by
        intro q _ sign j l
        obtain ⟨_, _, _, hdom_eq⟩ := hbg q sign j l
        rw [hdom_eq]
        exact Set.subset_univ _,
      current_background := by
        intro q _ sign j l z _
        obtain ⟨hv, _, _, _⟩ := hbg q sign j l
        simp only [hv z, hD q sign j l z, X.background_constant q z.re],
      real_background := by
        intro q sign j l u
        obtain ⟨_, hr, _, _⟩ := hbg q sign j l
        simp only [hr]
        rw [X.background_constant q u],
      background_bound := by
        intro q sign j l
        obtain ⟨_, _, hc, _⟩ := hbg q sign j l
        rw [hc]
        have h1 : ‖(((A.background (X.subsequence q) l : ℝ)) : ℂ)‖ + 1 ≤ M l + 1 := by
          linarith [hM l q]
        have h2 : M l + 1 ≤ (∑ j, (|M j| + 1)) + 1 := by
          have ha : M l ≤ |M l| := le_abs_self _
          have hb : |M l| + 1 ≤ ∑ j : Fin m, (|M j| + 1) := by
            rw [← Finset.add_sum_erase (Finset.univ) (fun j => (|M j| + 1))
              (Finset.mem_univ l)]
            exact le_add_of_nonneg_right
              (Finset.sum_nonneg (fun j _ => by positivity))
          linarith
        linarith [h1, h2],
      background_defect := fun q _ sign j l => ⟨0, fun z _ =>
        constant_background_defect (c := (((A.background (X.subsequence q) l : ℝ)) : ℂ))
          (fun w => by rw [hD q sign j l w, X.background_constant q w.re]) z⟩ }
  exact hV

/-- Synthetic band determinations from flag path data. Logarithms use
uniform fuel `m + 1`, which always unfolds and always covers the depth,
so summands meet the goal by single-step stability. -/
theorem flagDetermination (P : FreePath F) :
    ∃ (D : Bool → Fin m → BandDetermination P),
      (∀ sign j, (D sign j).domain = P.domain)
      ∧ (∀ sign j l z,
          (D sign j).background z l = (((P.referenceBackground z.re l : ℝ)) : ℂ))
      ∧ (∀ sign (j j' : Fin m), D sign j = D sign j') := by
  refine ⟨fun _ _ =>
    { domain := P.domain,
      domain_open := P.domain_open,
      background := fun z l => ((P.referenceBackground z.re l : ℝ) : ℂ),
      background_smooth := contDiffOn_pi' (fun l => detLogFuel_background P l),
      logarithm := fun i z => detLogFuel P (m + 1) i z,
      logarithm_smooth := fun i => detLogFuel_smooth P (m + 1) i,
      free_identity := by
        intro z _ l
        exact detLogFuel_free P _ l z,
      dependency_identity := by
        intro z _ i hi
        simp only [detLogFuel]
        split_ifs with h
        · exact absurd (Set.mem_range.mpr h) hi
        · have hsum : ∀ j : Fin m, j ∈ Finset.univ.filter (fun j => decide (i < j)) →
              detLogFuel P m j z = detLogFuel P (m + 1) j z := by
            intro j hj
            exact (detLogFuel_stable P m j (Nat.sub_le _ _) z).symm
          rw [Finset.sum_congr rfl (fun j hj => by rw [hsum j hj])]
          congr 1
          exact Finset.sum_subset (Finset.filter_subset _ _)
            (fun x _ hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq] at hx
              have hle : x ≤ i := le_of_not_gt hx
              rw [F.triangular i x hle]
              simp) },
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Uniform path estimates from controlled variations, via the proved
flag estimate kit at two extra orders.
Source: 02-flags.tex:366-407. -/
theorem displayedUniformEstimates {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B)
    (Jvar : ℕ) (V : ControlledPathVariations X Jvar) (hA : Saturated A)
    (N₀ : ℕ) (hN : N₀ + 2 ≤ Jvar) :
    Nonempty (UniformPathEstimates V N₀) :=
  Hilbert16.FlagPaths.uniform_estimates (S := N₀ + 2) hA (by omega) (by omega) hN (by omega)

/-- Adjacent band compatibility from band-independent determinations:
equal determinations give equal phases, and the rate gap is nonnegative.
Source: 02-flags.tex:351-364. -/
theorem displayedBandCompatible {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ}
    {width start : ℝ} (H : PathEstimates P D N width start)
    (hAdj : ∀ sign (j j' : Fin m), D sign j = D sign j') :
    Hilbert16.FlagContours.BandCompatible H start := by
  intro sign j h u hu t ht h2t
  rw [hAdj sign _ j]
  have hlt : j < (⟨j.val + 1, h⟩ : Fin m) :=
    Fin.lt_def.mpr (show j.val < j.val + 1 by omega)
  have hgap : 0 ≤ P.rate j u - P.rate ⟨j.val + 1, h⟩ u :=
    sub_nonneg.mpr (le_of_lt (H.rate_order j _ u hlt hu))
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ht hgap) (by norm_num))

/-- Per-anchor contour constructions from uniform estimates: the proved
buffered-contour kit consumes compatibility (above) with chosen side
weights and epsilon ceilings.
Source: 02-flags.tex:581-727. -/
theorem displayedContour {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {Jvar N₀ : ℕ}
    {V : ControlledPathVariations X Jvar} (U : UniformPathEstimates V N₀)
    (hAdj : ∀ (q : ℕ) sign (j j' : Fin m),
      (V.determination q) sign j = (V.determination q) sign j')
    (Awt K : ℝ) (hA : 0 < Awt) (hK : 2 ≤ K ∧ K ≤ 4)
    (eps : Fin m → ℝ) (hEps : ∀ j, 0 < eps j) (hwidth : 4 ≤ V.width) :
    ∀ (q : ℕ) (hq : U.first ≤ q),
      Nonempty (ContourConstruction (U.estimate q hq)
        Awt K eps) := by
  intro q hq
  exact Hilbert16.FlagContours.buffered_contours_of_compatible _ hwidth _ _ hA hK _ hEps
    ⟨_, displayedBandCompatible _ (fun sign j j' => hAdj q sign j j')⟩

/-- Real part of a complex exponential. -/
theorem complex_exp_re (w : ℂ) :
    (Complex.exp w).re = Real.exp w.re * Real.cos w.im := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- Cosine is even, via absolute value. -/
theorem real_cos_abs (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.cos_neg]

/-- Phase-general non-cancellation core: the same inference at any phase
bound `θ < π/2`. The flag side instantiates `θ` from whatever the rates
support (`|Im| ≤ 4/rate` needs `rate > 8/π` for some valid `θ`; slower
bands need the comparable-regime argument instead). -/
theorem capDenom_ne_of_cos {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (a θ : ℝ)
    (hθ1 : 0 ≤ θ) (hθ2 : θ < Real.pi / 2) (z w : ℂ)
    (himz : |z.im| ≤ θ) (himw : |w.im| ≤ θ)
    (hdom : T * Real.exp w.re < X * Real.cos θ * Real.exp (z.re - a)) :
    (X : ℂ) * Complex.exp (z - (a : ℂ)) + (T : ℂ) * Complex.exp w ≠ 0 := by
  have hcosθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2⟩
  have hθpi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hcosz : Real.cos θ ≤ Real.cos z.im := by
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθpi himz
    rwa [real_cos_abs] at h2
  have hcosw : Real.cos θ ≤ Real.cos w.im := by
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθpi himw
    rwa [real_cos_abs] at h2
  have e1 : (((X : ℂ)) * Complex.exp (z - (a : ℂ))).re =
      X * (Real.exp (z.re - a) * Real.cos z.im) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have e : (Complex.exp (z - (a : ℂ))).re =
        Real.exp (z.re - a) * Real.cos z.im := by
      rw [complex_exp_re]
      have hr1 : (z - (a : ℂ)).re = z.re - a := by simp
      have hi1 : (z - (a : ℂ)).im = z.im := by simp
      rw [hr1, hi1]
    rw [e]
    ring
  have e2 : (((T : ℂ)) * Complex.exp w).re =
      T * (Real.exp w.re * Real.cos w.im) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, complex_exp_re]
    ring
  have g1 : X * (Real.exp (z.re - a) * Real.cos θ) ≤
      (((X : ℂ)) * Complex.exp (z - (a : ℂ))).re := by
    rw [e1]
    have hc : Real.exp (z.re - a) * Real.cos θ ≤
        Real.exp (z.re - a) * Real.cos z.im :=
      mul_le_mul_of_nonneg_left hcosz (Real.exp_nonneg _)
    have h := mul_le_mul_of_nonneg_left hc (le_of_lt hX)
    linarith [h]
  have g2 : -(T * Real.exp w.re) ≤ (((T : ℂ)) * Complex.exp w).re := by
    rw [e2]
    have hc : Real.exp w.re * (-1) ≤ Real.exp w.re * Real.cos w.im :=
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (Real.exp_nonneg _)
    have h := mul_le_mul_of_nonneg_left hc (le_of_lt hT)
    linarith [h]
  have hre : 0 < (((X : ℂ)) * Complex.exp (z - (a : ℂ)) +
      ((T : ℂ)) * Complex.exp w).re := by
    rw [Complex.add_re]
    have hfin : (0 : ℝ) < X * (Real.exp (z.re - a) * Real.cos θ) -
        T * Real.exp w.re := by
      linear_combination hdom
    linarith [g1, g2, hfin]
  intro hcon
  have h0 : (((X : ℂ)) * Complex.exp (z - (a : ℂ)) +
      ((T : ℂ)) * Complex.exp w).re = 0 := by
    rw [hcon]
    rfl
  linarith

/-- Pure non-cancellation core for capped denominators: with controlled
phases (`|Im| ≤ 1`, so cosines stay above `cos 1 > 0`) and magnitude
domination of the first term, `X * exp (z - a) + T * exp w` cannot vanish.
The flag side supplies the phase bounds and the domination; this lemma
banks the complex-analytic inference. -/
theorem capDenom_ne {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (a : ℝ) (z w : ℂ)
    (himz : |z.im| ≤ 1) (himw : |w.im| ≤ 1)
    (hdom : T * Real.exp w.re < X * Real.cos 1 * Real.exp (z.re - a)) :
    (X : ℂ) * Complex.exp (z - (a : ℂ)) + (T : ℂ) * Complex.exp w ≠ 0 :=
  capDenom_ne_of_cos hX hT a 1 zero_le_one
    (by linarith [Real.pi_gt_three]) z w himz himw hdom

/-- A sum of two complex terms with separated magnitudes cannot vanish
(the nondegenerate term survives by the reverse triangle inequality). -/
theorem add_ne_zero_of_norm_separated {p q : ℂ} (hp : p ≠ 0)
    (h : ‖q‖ ≤ (1 / 2) * ‖p‖ ∨ ‖p‖ ≤ (1 / 2) * ‖q‖) : p + q ≠ 0 := by
  rcases h with h | h
  · intro hcon
    have hpq : p = -q := by linear_combination hcon
    have hnorm : ‖p‖ = ‖q‖ := by rw [hpq, norm_neg]
    have h0 : ‖p‖ ≤ 0 := by linarith [h, hnorm, norm_nonneg p]
    exact hp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg p)))
  · intro hcon
    have hpq : p = -q := by linear_combination hcon
    have hnorm : ‖p‖ = ‖q‖ := by rw [hpq, norm_neg]
    have h0 : ‖p‖ ≤ 0 := by linarith [h, hnorm, norm_nonneg p]
    exact hp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg p)))

/-- Separated-regime capped denominators: if the two terms differ in
magnitude by a factor of two, their sum cannot vanish, with no phase
hypothesis. Covers the off-comparable case of the manuscript cap
argument (02-flags.tex:523–530); the comparable case uses
`capDenom_ne[_of_cos]`. The remaining flag work is magnitude comparison
(`Re` values only, no imaginary parts). -/
theorem capDenom_ne_separated {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (a : ℝ)
    (z w : ℂ)
    (hsep : T * Real.exp w.re ≤ (1 / 2) * (X * Real.exp (z.re - a)) ∨
      X * Real.exp (z.re - a) ≤ (1 / 2) * (T * Real.exp w.re)) :
    (X : ℂ) * Complex.exp (z - (a : ℂ)) + (T : ℂ) * Complex.exp w ≠ 0 := by
  have hp : ((X : ℂ)) * Complex.exp (z - (a : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ne_of_gt hX) (Complex.exp_ne_zero _)
  have nX : ‖((X : ℂ)) * Complex.exp (z - (a : ℂ))‖ =
      X * Real.exp (z.re - a) := by
    rw [norm_mul, Complex.norm_exp]
    have hre : (z - (a : ℂ)).re = z.re - a := by simp
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  have nT : ‖((T : ℂ)) * Complex.exp w‖ = T * Real.exp w.re := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hT]
  refine add_ne_zero_of_norm_separated hp ?_
  rcases hsep with h | h
  · left
    rw [nT, nX]
    exact h
  · right
    rw [nX, nT]
    exact h


/-- Rate of the last node: its real function is the exponential.
Base case for rate theory (the last band is always fast; slow bands are
the hard case). -/
theorem nd_rate_last (A : FlagSequence F) (B : ℝ) (s : Fin m) (r : ℕ)
    (hfree : s ∈ Set.range F.freeNode) (hl : s.val + 1 = m) (u : ℝ) :
    deriv (nd A B s r s).R u = Real.exp u := by
  have h : (nd A B s r s).R = Real.exp := by
    rw [nd_last hfree hl]
  rw [h]
  exact congrFun Real.deriv_exp u

/-- Last-node rate positivity. -/
theorem nd_rate_last_pos (A : FlagSequence F) (B : ℝ) (s : Fin m) (r : ℕ)
    (hfree : s ∈ Set.range F.freeNode) (hl : s.val + 1 = m) (u : ℝ) :
    0 < deriv (nd A B s r s).R u := by
  rw [nd_rate_last A B s r hfree hl u]
  exact Real.exp_pos u

/-- A sum with controlled real-part ratio cannot vanish: factoring the
nonzero first term leaves `1 + Y / X` with positive real part. Phase-free
form of the comparable-regime non-cancellation, stated without
conjugation. -/
theorem add_ne_zero_of_re_ratio {X Y : ℂ}
    (h : -(1 / 2) * (X.re ^ 2 + X.im ^ 2) < Y.re * X.re + Y.im * X.im) :
    X + Y ≠ 0 := by
  intro hcon
  have h0 : X.re + Y.re = 0 := by simpa using congrArg Complex.re hcon
  have h1 : X.im + Y.im = 0 := by simpa using congrArg Complex.im hcon
  have hrY : Y.re = -X.re := by linear_combination h0
  have hiY : Y.im = -X.im := by linear_combination h1
  rw [hrY, hiY] at h
  nlinarith [sq_nonneg X.re, sq_nonneg X.im]

/-- Capped-node `X` term (first summand of the capped denominator). -/
def capXTerm (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (i : Fin m) (_hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (_hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (z : ℂ) : ℂ :=
  (capX (gapAt A r i (succNode i hlt)) (capTau (gapAt A r i (succNode i hlt)) (A.scale r (F.freeNode (capChild A hc))) ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) * A.scale r (F.freeNode (capChild A hc))) : ℂ) * Complex.exp (z - (anchorAt A s r : ℂ))

/-- Capped-node `Y` term (second summand of the capped denominator). -/
def capYTerm (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (i : Fin m) (_hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (_hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (z : ℂ) : ℂ :=
  (capTau (gapAt A r i (succNode i hlt)) (A.scale r (F.freeNode (capChild A hc))) ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) : ℂ) * Complex.exp (((nd A B s r (F.freeNode (capChild A hc))).G z))

/-- Level-function derivatives stay nonnegative: induction via
`hasDerivAt_levelFun`, using positivity of the exponential layer. -/
theorem levelFun_deriv_nonneg {h : ℝ → ℝ} (hs : Smooth h) {u : ℝ}
    (hh : 0 ≤ deriv h u) (n : ℕ) : 0 ≤ deriv (levelFun n h) u := by
  induction n with
  | zero => simpa [levelFun_zero] using hh
  | succ n ih =>
    have h1 := (hasDerivAt_levelFun hs n u).deriv
    have hpos : 0 < levelFun (n + 1) h u := by
      rw [levelFun_succ]
      exact Real.exp_pos _
    rw [h1]
    exact mul_nonneg (le_of_lt hpos) ih

/-- Capped-node rates stay positive when the next and child rates are
nonnegative: the cap derivative is at least the gap exponential times
`e^(-x/y)` (`cappedRate_lower`).
First floor of the conditional rate theory (boundary/dependent nodes
need their own analysis; dependent signs are unconstrained). -/
theorem cappedRate_pos (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (u : ℝ) (hr : GoodIndex A s r)
    (hDn : DifferentiableAt ℝ (nd A B s r (succNode i hlt)).R u)
    (hDc : Smooth (nd A B s r (F.freeNode (capChild A hc))).R)
    (hnext : 0 ≤ deriv (nd A B s r (succNode i hlt)).R u)
    (hchild : 0 ≤ deriv (nd A B s r (F.freeNode (capChild A hc))).R u) :
    0 < deriv (nd A B s r i).R u := by
  have hZ : 0 < A.scale r (F.freeNode (capChild A hc)) :=
    A.positive _ _
  have hx₀ : 0 < capX (gapAt A r i (succNode i hlt))
      (capTau (gapAt A r i (succNode i hlt))
        (A.scale r (F.freeNode (capChild A hc)))
        ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
        A.scale r (F.freeNode (capChild A hc))) :=
    capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
  refine lt_of_lt_of_le ?_ (cappedRate_lower r i hfree hlt hn hc u hr hDn hDc hnext hchild)
  exact mul_pos (mul_pos hx₀ (Real.exp_pos _)) (Real.exp_pos _)

/-- Uncapped-node rates stay positive when the next rate is nonnegative:
the gap exponential contributes a positive term. -/
theorem uncappedRate_pos (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ¬ ∃ d c, CapOwner A i d c)
    (u : ℝ) (hr : GoodIndex A s r)
    (hDn : DifferentiableAt ℝ (nd A B s r (succNode i hlt)).R u)
    (hnext : 0 ≤ deriv (nd A B s r (succNode i hlt)).R u) :
    0 < deriv (nd A B s r i).R u := by
  have hgap : 0 < gapAt A r i (succNode i hlt) := hr.2.1 i hlt hn
  rw [nd_uncapped hfree hlt hn hc]
  dsimp only
  have hexpH : HasDerivAt
      (fun t => expGap (gapAt A r i (succNode i hlt)) (anchorAt A s r) t)
      ((gapAt A r i (succNode i hlt)) * Real.exp (u - anchorAt A s r)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t - anchorAt A s r) 1 u :=
      (hasDerivAt_id u).sub_const (anchorAt A s r)
    simpa only [expGap, mul_one] using ((h1.exp).const_mul (gapAt A r i (succNode i hlt)))
  rw [deriv_fun_add hDn hexpH.differentiableAt, hexpH.deriv]
  have hexpPos : 0 < (gapAt A r i (succNode i hlt)) *
      Real.exp (u - anchorAt A s r) :=
    mul_pos hgap (Real.exp_pos _)
  exact add_pos_of_nonneg_of_pos hnext hexpPos

/-- Tower functions have nonnegative derivative when the base does:
the square root is an exponential tower, hence nonnegative, with
nonnegative derivative by induction. -/
theorem towerFun_deriv_nonneg {f : ℝ → ℝ} (hs : Smooth f) {u : ℝ}
    (hf : 0 ≤ deriv f u) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    0 ≤ deriv (towerFun ℓ f) u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hℓ)
  have h2f : Smooth (fun t => 2 * f t) := hs.const_mul 2
  have hLpos : 0 < levelFun (n.succ) (fun t => 2 * f t) u := by
    rw [levelFun_succ]
    exact Real.exp_pos _
  have hLd : HasDerivAt (fun t => levelFun (n.succ) (fun t => 2 * f t) t)
      (levelFun (n.succ) (fun t => 2 * f t) u * deriv (fun t => levelFun n (fun t => 2 * f t) t) u) u :=
    hasDerivAt_levelFun h2f n u
  have h2d : 0 ≤ deriv (fun t => 2 * f t) u := by
    have hd : DifferentiableAt ℝ f u := ((hs 1).differentiable (by norm_num) u)
    rw [deriv_const_mul 2 hd]
    exact mul_nonneg (by norm_num) hf
  have hLdnn : 0 ≤ deriv (fun t => levelFun (n.succ) (fun t => 2 * f t) t) u := by
    rw [hLd.deriv]
    exact mul_nonneg (le_of_lt hLpos) (levelFun_deriv_nonneg h2f h2d n)
  have hsq : (fun t => levelFun (n.succ) (fun t => 2 * f t) t ^ 2)
      = fun t => levelFun (n.succ) (fun t => 2 * f t) t * levelFun (n.succ) (fun t => 2 * f t) t := by
    funext t
    exact pow_two _
  have hdiff : DifferentiableAt ℝ (fun t => levelFun (n.succ) (fun t => 2 * f t) t) u :=
    hLd.differentiableAt
  rw [towerFun_eq (by omega : 0 < n.succ), hsq, deriv_fun_mul hdiff hdiff]
  exact add_nonneg (mul_nonneg hLdnn (le_of_lt hLpos)) (mul_nonneg (le_of_lt hLpos) hLdnn)

/-- Boundary rates stay positive when the descendant rate is nonnegative:
the tower contributes nonnegatively and the gap exponential positively.
The length is positive since the successor is not free. -/
theorem boundaryRate_pos (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∉ Set.range F.freeNode) (u : ℝ) (hr : GoodIndex A s r)
    (hDt : Smooth (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R)
    (hDt_nn : 0 ≤ deriv (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R u) :
    0 < deriv (nd A B s r i).R u := by
  have hℓ : 0 < chainLength (F := F) (succNode i hlt) :=
    chainLength_pos hn
  have hx₀ : 0 < towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) := by
    exact hr.2.2 i hfree hlt hn
  have h2f : Smooth (fun t => 2 * (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R t) :=
    hDt.const_mul 2
  have hL : Smooth (levelFun (chainLength (F := F) (succNode i hlt)) (fun t => 2 * (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R t)) :=
    levelFun_smooth h2f _
  have hT : Smooth (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) := by
    rw [towerFun_eq hℓ]
    simpa only [pow_two] using hL.mul hL
  have hTdiff : DifferentiableAt ℝ (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) u :=
    (hT 1).differentiable (by norm_num) u
  have hTnn : 0 ≤ deriv (towerFun (chainLength (F := F) (succNode i hlt)) (nd A B s r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))).R) u :=
    towerFun_deriv_nonneg hDt hDt_nn hℓ
  have hexpH : HasDerivAt (fun t => expGap (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) (anchorAt A s r) t)
      ((towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) * Real.exp (u - anchorAt A s r)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t - anchorAt A s r) 1 u :=
      (hasDerivAt_id u).sub_const (anchorAt A s r)
    simpa only [expGap, mul_one] using ((h1.exp).const_mul (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))))
  have hexpPos : 0 < (towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt))) * Real.exp (u - anchorAt A s r) :=
    mul_pos hx₀ (Real.exp_pos _)
  rw [nd_boundary hfree hlt hn]
  dsimp only
  rw [deriv_fun_add hTdiff hexpH.differentiableAt, hexpH.deriv]
  exact add_pos_of_nonneg_of_pos hTnn hexpPos

/-- Comparable-regime flag premise: where the two capped terms have
comparable magnitude (neither dominates by a factor of two), their
real-part cross term stays above `-(1 / 2)` of the squared modulus.
This is the single remaining flag input for the repaired domains hole —
the separated regimes need no flag bounds (pure norm trichotomy in the
assembly below). -/
def ComparableArgBound (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (hB : 0 ≤ B) (hs : s.val + 1 = m) (r : ℕ) (hr : GoodIndex A s r) : Prop :=
  ∀ (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (j : Fin m) (z : ℂ),
    z ∈ angularRange (freePathAt (A := A) (B := B) (s := s) hB hs r hr) j 4
      ((freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor - B) →
    (1 / 2) * ‖capXTerm A B s r i hfree hlt hn hc z‖ ≤
      ‖capYTerm A B s r i hfree hlt hn hc z‖ →
    (1 / 2) * ‖capYTerm A B s r i hfree hlt hn hc z‖ ≤
      ‖capXTerm A B s r i hfree hlt hn hc z‖ →
    -(1 / 2) * ((capXTerm A B s r i hfree hlt hn hc z).re ^ 2 +
      (capXTerm A B s r i hfree hlt hn hc z).im ^ 2) <
      (capYTerm A B s r i hfree hlt hn hc z).re *
        (capXTerm A B s r i hfree hlt hn hc z).re +
      (capYTerm A B s r i hfree hlt hn hc z).im *
        (capXTerm A B s r i hfree hlt hn hc z).im

theorem flagVariationDomainsAt_of_bounds {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {s : Fin m} (hB : 0 ≤ B) (hs : s.val + 1 = m)
    (r : ℕ) (hr : GoodIndex A s r)
    (harg : ComparableArgBound (F := F) A B s hB hs r hr) (j : Fin m) :
    angularRange (freePathAt (A := A) (B := B) (s := s) hB hs r hr) j 4
      ((freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor - B) ⊆
      (freePathAt (A := A) (B := B) (s := s) hB hs r hr).domain := by
  intro z hz
  have hre : (freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor - B <
      z.re := hz.1
  have han : (freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor =
      anchorAt A s r := rfl
  rw [han] at hre
  show anchorAt A s r - B - 1 < z.re ∧
    ∀ i, AnalyticAt ℂ (nd A B s r i).G z ∧ (nd A B s r i).D z ≠ 0
  refine ⟨by linarith, ?_⟩
  refine down_induction fun i ih => ?_
  have hden : (nd A B s r i).D z ≠ 0 := by
    by_cases hfree : i ∈ Set.range F.freeNode
    · by_cases hl : i.val + 1 = m
      · rw [nd_last hfree hl]
        exact one_ne_zero
      · have hlt : i.val + 1 < m := by have := i.isLt; omega
        by_cases hn : succNode i hlt ∈ Set.range F.freeNode
        · by_cases hc : ∃ d c, CapOwner A i d c
          · rw [nd_capped hfree hlt hn hc]
            have hZ : 0 < A.scale r (F.freeNode (capChild A hc)) :=
              A.positive _ _
            have hτ : 0 < capTau (gapAt A r i (succNode i hlt))
                (A.scale r (F.freeNode (capChild A hc)))
                ((nd A B s r (F.freeNode (capChild A hc))).R
                  (anchorAt A s r - B)) :=
              capTau_pos _ _ _
            have hx₀ : 0 < capX (gapAt A r i (succNode i hlt))
                (capTau (gapAt A r i (succNode i hlt))
                  (A.scale r (F.freeNode (capChild A hc)))
                  ((nd A B s r (F.freeNode (capChild A hc))).R
                    (anchorAt A s r - B)) *
                  A.scale r (F.freeNode (capChild A hc))) :=
              capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
            have hXne : (((capX (gapAt A r i (succNode i hlt))
                (capTau (gapAt A r i (succNode i hlt))
                  (A.scale r (F.freeNode (capChild A hc)))
                  ((nd A B s r (F.freeNode (capChild A hc))).R
                    (anchorAt A s r - B)) *
                  A.scale r (F.freeNode (capChild A hc))) : ℝ) : ℂ) *
                Complex.exp (z - (anchorAt A s r : ℂ))) ≠ 0 := by
              refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
              exact_mod_cast ne_of_gt hx₀
            have hYne : (((capTau (gapAt A r i (succNode i hlt))
                (A.scale r (F.freeNode (capChild A hc)))
                ((nd A B s r (F.freeNode (capChild A hc))).R
                  (anchorAt A s r - B)) : ℝ) : ℂ) *
                Complex.exp ((nd A B s r (F.freeNode (capChild A hc))).G z)) ≠ 0 := by
              refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
              exact_mod_cast ne_of_gt hτ
            dsimp only
            exact hYne
          · rw [nd_uncapped hfree hlt hn hc]
            exact one_ne_zero
        · rw [nd_boundary hfree hlt hn]
          exact one_ne_zero
    · rw [nd_dependent hfree]
      exact one_ne_zero
  exact ⟨nd_G_analytic i (fun j hj => (ih j hj).1) hden, hden⟩

/-- Middle-band emptiness from a ratio bound: when the magnitude ratio
`‖X‖ / ‖Y‖` stays below one half, the comparable-band hypotheses
contradict each other and the Re-ratio conclusion follows vacuously.
The ratio bound is discharged separately per child kind (squeeze for
last-child caps with exact `Re G`, `Re G`-dominance with margin
otherwise); this lemma only unwraps the cap-term norms and closes the
ratio algebra, so it needs no analytic input beyond `GoodIndex`. -/
theorem comparableBand_empty_of_ratio {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (hr : GoodIndex A s r) (z : ℂ)
    (hsq : (capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) /
        capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) *
        Real.exp (z.re - anchorAt A s r - ((nd A B s r (F.freeNode (capChild A hc))).G z).re) < 1 / 2)
    (_hXge : (1 / 2) * ‖capXTerm A B s r i hfree hlt hn hc z‖ ≤ ‖capYTerm A B s r i hfree hlt hn hc z‖)
    (hYge : (1 / 2) * ‖capYTerm A B s r i hfree hlt hn hc z‖ ≤ ‖capXTerm A B s r i hfree hlt hn hc z‖) :
    -(1 / 2) * ((capXTerm A B s r i hfree hlt hn hc z).re ^ 2 +
      (capXTerm A B s r i hfree hlt hn hc z).im ^ 2) <
      (capYTerm A B s r i hfree hlt hn hc z).re *
        (capXTerm A B s r i hfree hlt hn hc z).re +
      (capYTerm A B s r i hfree hlt hn hc z).im *
        (capXTerm A B s r i hfree hlt hn hc z).im := by
  have hZ : 0 < A.scale r (F.freeNode (capChild A hc)) :=
    A.positive _ _
  have hτ : 0 < capTau (gapAt A r i (succNode i hlt))
      (A.scale r (F.freeNode (capChild A hc)))
      ((nd A B s r (F.freeNode (capChild A hc))).R
        (anchorAt A s r - B)) :=
    capTau_pos _ _ _
  have hx₀ : 0 < capX (gapAt A r i (succNode i hlt))
      (capTau (gapAt A r i (succNode i hlt))
        (A.scale r (F.freeNode (capChild A hc)))
        ((nd A B s r (F.freeNode (capChild A hc))).R
          (anchorAt A s r - B)) *
        A.scale r (F.freeNode (capChild A hc))) :=
    capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
  have hX : ‖capXTerm A B s r i hfree hlt hn hc z‖ =
      capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) *
        Real.exp (z.re - anchorAt A s r) := by
    unfold capXTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀,
      Complex.norm_exp]
    congr 1
  have hY : ‖capYTerm A B s r i hfree hlt hn hc z‖ =
      capTau (gapAt A r i (succNode i hlt))
        (A.scale r (F.freeNode (capChild A hc)))
        ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
        Real.exp (((nd A B s r (F.freeNode (capChild A hc))).G z).re) := by
    unfold capYTerm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      Complex.norm_exp]
  have hYpos : 0 < ‖capYTerm A B s r i hfree hlt hn hc z‖ := by
    rw [hY]
    exact mul_pos hτ (Real.exp_pos _)
  have hratio : ‖capXTerm A B s r i hfree hlt hn hc z‖ /
      ‖capYTerm A B s r i hfree hlt hn hc z‖ =
      (capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) /
        capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) *
        Real.exp (z.re - anchorAt A s r - ((nd A B s r (F.freeNode (capChild A hc))).G z).re) := by
    rw [hX, hY, ← div_mul_div_comm, ← Real.exp_sub]
  have hratio_lt : ‖capXTerm A B s r i hfree hlt hn hc z‖ /
      ‖capYTerm A B s r i hfree hlt hn hc z‖ < 1 / 2 := by
    rw [hratio]
    exact hsq
  have hge : (1 / 2 : ℝ) ≤ ‖capXTerm A B s r i hfree hlt hn hc z‖ /
      ‖capYTerm A B s r i hfree hlt hn hc z‖ := by
    have h := mul_lt_mul_of_pos_right hratio_lt hYpos
    rw [div_mul_cancel₀ _ (ne_of_gt hYpos)] at h
    linarith
  exact (not_lt_of_ge hge hratio_lt).elim

/-- The fixed-index premise from per-pair ratio bounds: the band
emptiness core discharges every comparable case, so the Re-ratio
follows. The ratio bound is discharged per child kind afterwards
(last-child caps via floors + squeeze, general caps via `Re G`
dominance co-hypotheses). -/
theorem comparableArgBound_of_ratio {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (hr : GoodIndex A s r) (hB : 0 ≤ B) (hs : s.val + 1 = m)
    (hratio : ∀ (i : Fin m) (_hfree : i ∈ Set.range F.freeNode)
      (hlt : i.val + 1 < m) (_hn : succNode i hlt ∈ Set.range F.freeNode)
      (hc : ∃ d c, CapOwner A i d c) (j : Fin m) (z : ℂ),
      z ∈ angularRange (freePathAt (A := A) (B := B) (s := s) hB hs r hr) j 4
        ((freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor - B) →
      (capX (gapAt A r i (succNode i hlt))
          (capTau (gapAt A r i (succNode i hlt))
            (A.scale r (F.freeNode (capChild A hc)))
            ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
            A.scale r (F.freeNode (capChild A hc))) /
          capTau (gapAt A r i (succNode i hlt))
            (A.scale r (F.freeNode (capChild A hc)))
            ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) *
          Real.exp (z.re - anchorAt A s r - ((nd A B s r (F.freeNode (capChild A hc))).G z).re) < 1 / 2) :
    ComparableArgBound (F := F) A B s hB hs r hr := by
  intro i hfree hlt hn hc j z hz hXge hYge
  exact comparableBand_empty_of_ratio r i hfree hlt hn hc hr z
    (hratio i hfree hlt hn hc j z hz) hXge hYge

/-- Tail discharge for last-child caps: uniform floors plus the anchor
threshold feed the gap-form squeeze, whose ratio bound makes the
comparable band vacuous (`comparableBand_empty_of_ratio`). The child
log is required to be exactly `Complex.exp` (last-child case, via
`nd_last`); general children need the `Re G`-dominance co-hypothesis
instead. -/
theorem comparableTail_lastChild_of_bounds {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {s : Fin m}
    (r : ℕ) (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c)
    (hr : GoodIndex A s r) (Rmin : ℝ) (hR : 8 / Real.pi < Rmin)
    (hfloor : ∀ (j : Fin m) (u : ℝ), anchorAt A s r - B < u →
      Rmin ≤ deriv (nd A B s r j).R u)
    (hB : 0 ≤ B) (hs : s.val + 1 = m)
    (hAB : -Real.log (Real.cos (4 / Rmin)) ≤ anchorAt A s r - B)
    (hG : (nd A B s r (F.freeNode (capChild A hc))).G = Complex.exp)
    (hA : Real.log (2 * capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) /
        capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) - B <
        Real.cos (4 / Rmin) * Real.exp (anchorAt A s r - B))
    (j : Fin m) (z : ℂ)
    (hz : z ∈ angularRange (freePathAt (A := A) (B := B) (s := s) hB hs r hr) j 4
      ((freePathAt (A := A) (B := B) (s := s) hB hs r hr).anchor - B))
    (hXge : (1 / 2) * ‖capXTerm A B s r i hfree hlt hn hc z‖ ≤ ‖capYTerm A B s r i hfree hlt hn hc z‖)
    (hYge : (1 / 2) * ‖capYTerm A B s r i hfree hlt hn hc z‖ ≤ ‖capXTerm A B s r i hfree hlt hn hc z‖) :
    -(1 / 2) * ((capXTerm A B s r i hfree hlt hn hc z).re ^ 2 +
      (capXTerm A B s r i hfree hlt hn hc z).im ^ 2) <
      (capYTerm A B s r i hfree hlt hn hc z).re *
        (capXTerm A B s r i hfree hlt hn hc z).re +
      (capYTerm A B s r i hfree hlt hn hc z).im *
        (capXTerm A B s r i hfree hlt hn hc z).im := by
  have hZ : 0 < A.scale r (F.freeNode (capChild A hc)) :=
    A.positive _ _
  have hτ : 0 < capTau (gapAt A r i (succNode i hlt))
      (A.scale r (F.freeNode (capChild A hc)))
      ((nd A B s r (F.freeNode (capChild A hc))).R
        (anchorAt A s r - B)) :=
    capTau_pos _ _ _
  have hx₀ : 0 < capX (gapAt A r i (succNode i hlt))
      (capTau (gapAt A r i (succNode i hlt))
        (A.scale r (F.freeNode (capChild A hc)))
        ((nd A B s r (F.freeNode (capChild A hc))).R
          (anchorAt A s r - B)) *
        A.scale r (F.freeNode (capChild A hc))) :=
    capX_pos (hr.2.1 i hlt hn) (capTau_mul_ge hZ)
  have hRle : Rmin ≤ deriv (nd A B s r j).R z.re := hfloor j z.re hz.1
  have h8 : (0 : ℝ) < 8 / Real.pi := by positivity
  have hRpos : 0 < deriv (nd A B s r j).R z.re :=
    lt_of_lt_of_le (lt_trans h8 hR) hRle
  have hv : |z.im| ≤ 4 / deriv (nd A B s r j).R z.re := le_of_lt hz.2
  have hsq0 := ratio_lt_half_of_rate_floor hx₀ hτ hB hR hRle hRpos hv hz.1 hAB hA
  have hsq : (capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) /
        capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B))) *
        Real.exp (z.re - anchorAt A s r - ((nd A B s r (F.freeNode (capChild A hc))).G z).re) < 1 / 2 := by
    rw [hG, Complex.exp_re]
    exact hsq0
  exact comparableBand_empty_of_ratio r i hfree hlt hn hc hr z hsq hXge hYge

/-- Rate of any free node at the last index `i.val + 1 = m`. -/
theorem nd_rate_last_at (A : FlagSequence F) (B : ℝ) (s : Fin m) (r : ℕ)
    (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hl : i.val + 1 = m) (u : ℝ) :
    deriv (nd A B s r i).R u = Real.exp u := by
  have h : (nd A B s r i).R = Real.exp := by
    rw [nd_last hfree hl]
  rw [h]
  exact congrFun Real.deriv_exp u

/-- Downward-induction rate nonnegativity when dependent coefficients are
nonnegative. -/
theorem nd_rate_nonneg_of_coeff_nonneg (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r)
    (hcoeff : ∀ i j : Fin m, i < j → 0 ≤ F.coefficient i j)
    (u : ℝ) (i : Fin m) :
    0 ≤ deriv (nd A B s r i).R u := by
  revert i
  refine down_induction fun i ih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_rate_last_at A B s r i hfree hl u]
      exact (Real.exp_pos u).le
    · have hlt : i.val + 1 < m := by have := i.isLt; omega
      by_cases hn : succNode i hlt ∈ Set.range F.freeNode
      · by_cases hc : ∃ d c, CapOwner A i d c
        · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
          exact (cappedRate_pos A B s r i hfree hlt hn hc u hr
            ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
            (fun n => (nd_smooth hr (F.freeNode (capChild A hc))).of_le (by exact_mod_cast le_top))
            (ih (succNode i hlt) (succNode_lt i hlt))
            (ih (F.freeNode (capChild A hc)) hic)).le
        · exact (uncappedRate_pos A B s r i hfree hlt hn hc u hr
            ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
            (ih (succNode i hlt) (succNode_lt i hlt))).le
      · have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
          lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
        exact (boundaryRate_pos A B s r i hfree hlt hn u hr
          (fun n => (nd_smooth hr _).of_le (by exact_mod_cast le_top))
          (ih _ hit)).le
  · exact dependentRate_nonneg r i hfree u hr (hcoeff i) ih

/-- Downward-induction rate nonnegativity under leading-term domination at
dependent nodes (no sign restriction on non-leading coefficients). -/
theorem nd_rate_nonneg_of_dependent_hyp (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r) (u : ℝ)
    (hsmall : ∀ (i : Fin m) (hfree : i ∉ Set.range F.freeNode) (j : Fin m),
      leadingOf i hfree < j →
      Real.exp ((nd A B s r j).R u) ≤ affRatio (F.coefficient i)
        (leadingOf i hfree) * Real.exp ((nd A B s r (leadingOf i hfree)).R u))
    (hrate_le : ∀ (i : Fin m) (hfree : i ∉ Set.range F.freeNode) (j : Fin m),
      leadingOf i hfree < j →
      deriv (nd A B s r j).R u ≤ deriv (nd A B s r (leadingOf i hfree)).R u)
    (hbg : ∀ (i : Fin m) (hfree : i ∉ Set.range F.freeNode),
      |A.background r i| ≤ F.coefficient i (leadingOf i hfree) / 8 *
        Real.exp ((nd A B s r (leadingOf i hfree)).R u))
    (i : Fin m) :
    0 ≤ deriv (nd A B s r i).R u := by
  revert i
  refine down_induction fun i ih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · by_cases hl : i.val + 1 = m
    · rw [nd_rate_last_at A B s r i hfree hl u]
      exact (Real.exp_pos u).le
    · have hlt : i.val + 1 < m := by have := i.isLt; omega
      by_cases hn : succNode i hlt ∈ Set.range F.freeNode
      · by_cases hc : ∃ d c, CapOwner A i d c
        · have hic : i < F.freeNode (capChild A hc) := (capChild_spec A hc).2.2.1
          exact (cappedRate_pos A B s r i hfree hlt hn hc u hr
            ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
            (fun n => (nd_smooth hr (F.freeNode (capChild A hc))).of_le (by exact_mod_cast le_top))
            (ih (succNode i hlt) (succNode_lt i hlt))
            (ih (F.freeNode (capChild A hc)) hic)).le
        · exact (uncappedRate_pos A B s r i hfree hlt hn hc u hr
            ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
            (ih (succNode i hlt) (succNode_lt i hlt))).le
      · have hit : i < descendant (F := F) (succNode i hlt) (chainLength (F := F) (succNode i hlt)) :=
          lt_of_lt_of_le (succNode_lt i hlt) (descendant_ge _ _)
        exact (boundaryRate_pos A B s r i hfree hlt hn u hr
          (fun n => (nd_smooth hr _).of_le (by exact_mod_cast le_top))
          (ih _ hit)).le
  · have hlc := leadingChild_leadingOf hfree
    have hlow := dependentRate_lower r i hfree u hr (hsmall i hfree) (hrate_le i hfree)
      (fun j hj => ih j (lt_of_lt_of_le hlc.2.1 hj)) (hbg i hfree)
    have hnn : 0 ≤ 3 / 4 * F.coefficient i (leadingOf i hfree) *
        (Real.exp ((nd A B s r (leadingOf i hfree)).R u) *
          deriv (nd A B s r (leadingOf i hfree)).R u) :=
      mul_nonneg (mul_nonneg (by norm_num) hlc.2.2.1.le)
        (mul_nonneg (Real.exp_pos _).le (ih _ hlc.2.1))
    exact hnn.trans hlow

/-- Controlled path variations assembled directly from `ExplicitFlagPaths` and
angular-range domain inclusions, discharging background boundedness via
`flagBackgroundBounded`, background controls via `flagVariationBackground`, and
synthetic band determinations via `flagDetermination`. -/
theorem displayedVariations_of_domains {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) (N : ℕ)
    (hdom : ∀ (q : ℕ) (j : Fin m),
      angularRange (X.path q) j 4 ((X.path q).anchor - B) ⊆ (X.path q).domain) :
    ∃ (V : ControlledPathVariations X N),
      V.width = 4 ∧
      (∀ q sign (j j' : Fin m), (V.determination q) sign j = (V.determination q) sign j') := by
  choose D hDdom hD hDadj using fun q => flagDetermination (X.path q)
  choose M hM using fun l => flagBackgroundBounded A l
  obtain ⟨bg, hbg⟩ := flagVariationBackground X N
  refine ⟨displayedVariations X N D hD hDdom M (fun l q => hM l (X.subsequence q)) hdom bg hbg,
    rfl, hDadj⟩

/-- Uncapped-node rate lower bound under dependent-node domination hypotheses
(rate nonnegativity of the successor node is discharged automatically by
`nd_rate_nonneg_of_dependent_hyp`). -/
theorem nd_uncappedRate_lower_of_dependent_hyp (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r) (u : ℝ)
    (hsmall : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      Real.exp ((nd A B s r l).R u) ≤ affRatio (F.coefficient j)
        (leadingOf j hfree) * Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (hrate_le : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      deriv (nd A B s r l).R u ≤ deriv (nd A B s r (leadingOf j hfree)).R u)
    (hbg : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode),
      |A.background r j| ≤ F.coefficient j (leadingOf j hfree) / 8 *
        Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ¬ ∃ d c, CapOwner A i d c) :
    gapAt A r i (succNode i hlt) * Real.exp (u - anchorAt A s r) ≤
      deriv (nd A B s r i).R u :=
  uncappedRate_lower r i hfree hlt hn hc u
    ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
    (nd_rate_nonneg_of_dependent_hyp A B s r hr u hsmall hrate_le hbg (succNode i hlt))

/-- Boundary-node rate lower bound under dependent-node domination hypotheses
(rate nonnegativity of the terminal descendant is discharged automatically by
`nd_rate_nonneg_of_dependent_hyp`). -/
theorem nd_boundaryRate_lower_of_dependent_hyp (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r) (u : ℝ)
    (hsmall : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      Real.exp ((nd A B s r l).R u) ≤ affRatio (F.coefficient j)
        (leadingOf j hfree) * Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (hrate_le : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      deriv (nd A B s r l).R u ≤ deriv (nd A B s r (leadingOf j hfree)).R u)
    (hbg : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode),
      |A.background r j| ≤ F.coefficient j (leadingOf j hfree) / 8 *
        Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∉ Set.range F.freeNode) :
    towerX (A.scale r i) (A.scale r (descendant (F := F) (succNode i hlt)
      (chainLength (F := F) (succNode i hlt)))) (chainLength (F := F) (succNode i hlt)) *
      Real.exp (u - anchorAt A s r) ≤ deriv (nd A B s r i).R u :=
  boundaryRate_lower r i hfree hlt hn u hr
    (fun n => (nd_smooth hr _).of_le (by exact_mod_cast le_top))
    (nd_rate_nonneg_of_dependent_hyp A B s r hr u hsmall hrate_le hbg _)

/-- Capped-node rate lower bound under dependent-node domination hypotheses
(rate nonnegativity of the successor and cap-child nodes is discharged
automatically by `nd_rate_nonneg_of_dependent_hyp`). -/
theorem nd_cappedRate_lower_of_dependent_hyp (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r) (u : ℝ)
    (hsmall : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      Real.exp ((nd A B s r l).R u) ≤ affRatio (F.coefficient j)
        (leadingOf j hfree) * Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (hrate_le : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      deriv (nd A B s r l).R u ≤ deriv (nd A B s r (leadingOf j hfree)).R u)
    (hbg : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode),
      |A.background r j| ≤ F.coefficient j (leadingOf j hfree) / 8 *
        Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (i : Fin m) (hfree : i ∈ Set.range F.freeNode) (hlt : i.val + 1 < m)
    (hn : succNode i hlt ∈ Set.range F.freeNode) (hc : ∃ d c, CapOwner A i d c) :
    (capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) * Real.exp (u - anchorAt A s r)) *
      Real.exp (-((capX (gapAt A r i (succNode i hlt))
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          A.scale r (F.freeNode (capChild A hc))) * Real.exp (u - anchorAt A s r)) /
        (capTau (gapAt A r i (succNode i hlt))
          (A.scale r (F.freeNode (capChild A hc)))
          ((nd A B s r (F.freeNode (capChild A hc))).R (anchorAt A s r - B)) *
          Real.exp ((nd A B s r (F.freeNode (capChild A hc))).R u)))) ≤
      deriv (nd A B s r i).R u :=
  cappedRate_lower r i hfree hlt hn hc u hr
    ((nd_smooth hr (succNode i hlt)).differentiable (by simp) u)
    (fun n => (nd_smooth hr (F.freeNode (capChild A hc))).of_le (by exact_mod_cast le_top))
    (nd_rate_nonneg_of_dependent_hyp A B s r hr u hsmall hrate_le hbg (succNode i hlt))
    (nd_rate_nonneg_of_dependent_hyp A B s r hr u hsmall hrate_le hbg (F.freeNode (capChild A hc)))

/-- Dependent-node rate lower bound under dependent-node domination hypotheses
(rate nonnegativity of later nodes is discharged automatically by
`nd_rate_nonneg_of_dependent_hyp`). -/
theorem nd_dependentRate_lower_of_dependent_hyp (A : FlagSequence F) (B : ℝ) (s : Fin m)
    (r : ℕ) (hr : GoodIndex A s r) (u : ℝ)
    (hsmall : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      Real.exp ((nd A B s r l).R u) ≤ affRatio (F.coefficient j)
        (leadingOf j hfree) * Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (hrate_le : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode) (l : Fin m),
      leadingOf j hfree < l →
      deriv (nd A B s r l).R u ≤ deriv (nd A B s r (leadingOf j hfree)).R u)
    (hbg : ∀ (j : Fin m) (hfree : j ∉ Set.range F.freeNode),
      |A.background r j| ≤ F.coefficient j (leadingOf j hfree) / 8 *
        Real.exp ((nd A B s r (leadingOf j hfree)).R u))
    (i : Fin m) (hfree : i ∉ Set.range F.freeNode) :
    3 / 4 * F.coefficient i (leadingOf i hfree) *
      (Real.exp ((nd A B s r (leadingOf i hfree)).R u) *
        deriv (nd A B s r (leadingOf i hfree)).R u) ≤
      deriv (nd A B s r i).R u :=
  dependentRate_lower r i hfree u hr (hsmall i hfree) (hrate_le i hfree)
    (fun j _ => nd_rate_nonneg_of_dependent_hyp A B s r hr u hsmall hrate_le hbg j)
    (hbg i hfree)

/-- Uniform path estimates and buffered contours assembled directly from
`ExplicitFlagPaths`, saturation, and angular-range domain inclusions. -/
theorem displayedContours_of_domains {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) (hA : Saturated A)
    (N₀ : ℕ) (Awt K : ℝ) (hAwt : 0 < Awt) (hK : 2 ≤ K ∧ K ≤ 4)
    (eps : Fin m → ℝ) (hEps : ∀ j, 0 < eps j)
    (hdom : ∀ (q : ℕ) (j : Fin m),
      angularRange (X.path q) j 4 ((X.path q).anchor - B) ⊆ (X.path q).domain) :
    ∃ (V : ControlledPathVariations X (N₀ + 2)) (U : UniformPathEstimates V N₀),
      ∀ (q : ℕ) (hq : U.first ≤ q),
        Nonempty (ContourConstruction (U.estimate q hq) Awt K eps) := by
  obtain ⟨V, hwidth, hAdj⟩ := displayedVariations_of_domains X (N₀ + 2) hdom
  obtain ⟨U⟩ := displayedUniformEstimates X (N₀ + 2) V hA N₀ le_rfl
  exact ⟨V, U, displayedContour U hAdj Awt K hAwt hK eps hEps (by linarith [hwidth])⟩

#print axioms Hilbert16.ExponentialMonomial.capDenom_ne_of_cos
#print axioms Hilbert16.ExponentialMonomial.add_ne_zero_of_norm_separated
#print axioms Hilbert16.ExponentialMonomial.add_ne_zero_of_re_ratio
#print axioms Hilbert16.ExponentialMonomial.flagVariationDomainsAt_of_bounds
#print axioms Hilbert16.ExponentialMonomial.nd_rate_last
#print axioms Hilbert16.ExponentialMonomial.comparableBand_empty_of_ratio
#print axioms Hilbert16.ExponentialMonomial.comparableArgBound_of_ratio
#print axioms Hilbert16.ExponentialMonomial.comparableTail_lastChild_of_bounds
#print axioms Hilbert16.ExponentialMonomial.nd_rate_nonneg_of_coeff_nonneg
#print axioms Hilbert16.ExponentialMonomial.nd_rate_nonneg_of_dependent_hyp
#print axioms Hilbert16.ExponentialMonomial.displayedVariations_of_domains
#print axioms Hilbert16.ExponentialMonomial.nd_uncappedRate_lower_of_dependent_hyp
#print axioms Hilbert16.ExponentialMonomial.nd_boundaryRate_lower_of_dependent_hyp
#print axioms Hilbert16.ExponentialMonomial.nd_cappedRate_lower_of_dependent_hyp
#print axioms Hilbert16.ExponentialMonomial.nd_dependentRate_lower_of_dependent_hyp
#print axioms Hilbert16.ExponentialMonomial.displayedContours_of_domains

end Hilbert16.ExponentialMonomial
