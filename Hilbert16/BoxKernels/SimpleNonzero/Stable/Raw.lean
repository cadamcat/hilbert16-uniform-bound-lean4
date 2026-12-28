import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Subarc
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
/-!
# Stable letters of a root branch: raw kernel arguments

The stable kernel arguments of a bounded-ratio passage are the additive
length `S = Q - q`, the input state and the parameters
`η = (ω, χ, δ, M)` with `M = S / q`; they are read off the raw additive
arguments `(q, Q, δ, χ, v, ω)` of the same endpoint readings.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

/-- The stable kernel point with damping `q`, input `v` and parameters `η`. -/
def stPoint {m : ℕ} (q v : ℝ) (η : Space m) : Space (m + 1 + 1) :=
  (stableLayout m).symm (q, v, η)

theorem stPoint_layout {m : ℕ} (q v : ℝ) (η : Space m) :
    stableLayout m (stPoint q v η) = (q, v, η) :=
  (stableLayout m).apply_symm_apply _

theorem stPoint_init {m : ℕ} (q v : ℝ) (η : Space m) :
    Fin.init (stPoint q v η) 0 = q ∧ stPoint q v η (Fin.last _) = v ∧
      Fin.tail (Fin.init (stPoint q v η)) = η := by
  have h := stPoint_layout q v η
  exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩

theorem stPoint_snoc {m : ℕ} (q v y : ℝ) (η : Space m) :
    Fin.snoc (Fin.init (stPoint q v η)) y = stPoint q y η := by
  apply (stableLayout m).injective
  rw [stPoint_layout]
  obtain ⟨h1, -, h3⟩ := stPoint_init q v η
  show (Fin.init (Fin.snoc (Fin.init (stPoint q v η)) y) 0,
    Fin.snoc (Fin.init (stPoint q v η)) y (Fin.last _),
    Fin.tail (Fin.init (Fin.snoc (Fin.init (stPoint q v η)) y))) = (q, y, η)
  simp only [Fin.init_snoc, Fin.snoc_last]
  rw [h1, h3]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem slowActionParameter_analytic {k n : ℕ} {ω : X → Space k} {χ : X → Space n}
    {δ M : X → ℝ} {x : X} (hω : ∀ l, AnalyticAt ℝ (fun x => ω x l) x)
    (hχ : ∀ j, AnalyticAt ℝ (fun x => χ x j) x) (hδ : AnalyticAt ℝ δ x)
    (hM : AnalyticAt ℝ M x) :
    AnalyticAt ℝ (fun x => (slowActionParameter (ω x) (χ x) (δ x) (M x) : Space (k + n + 2))) x := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [slowActionParameter, Fin.append_left]; exact hω l
    · simp only [slowActionParameter, Fin.append_left, Fin.append_right]; exact hχ l
  · simp only [slowActionParameter, Fin.append_right]
    fin_cases i
    · simpa using hδ
    · simpa using hM

theorem stPoint_analytic {m : ℕ} {q v : X → ℝ} {η : X → Space m} {x : X}
    (hq : AnalyticAt ℝ q x) (hv : AnalyticAt ℝ v x) (hη : AnalyticAt ℝ η x) :
    AnalyticAt ℝ (fun x => stPoint (q x) (v x) (η x)) x :=
  ((stableLayout m).symm.toContinuousLinearMap.analyticAt _).comp (hq.prod (hv.prod hη))

section OfAdd

variable {s p : ℕ}

/-- The stable point of a raw additive point. -/
def stOfAdd (x : Space (addDim s p)) : Space (p + s + 2 + 1 + 1) :=
  stPoint (addOuter x - addInner x) (addInput x)
    (slowActionParameter (addParam x) (addAmp x) (addDelta x)
      ((addOuter x - addInner x) / addInner x))

theorem addEquiv_coord_analytic (x : Space (addDim s p)) :
    AnalyticAt ℝ (addInner (s := s) (p := p)) x ∧ AnalyticAt ℝ (addOuter (s := s) (p := p)) x ∧
      AnalyticAt ℝ (addDelta (s := s) (p := p)) x ∧ AnalyticAt ℝ (addAmp (s := s) (p := p)) x ∧
      AnalyticAt ℝ (addInput (s := s) (p := p)) x ∧ AnalyticAt ℝ (addParam (s := s) (p := p)) x := by
  have hE := (addEquiv s p).toContinuousLinearMap.analyticAt x
  have h1 : AnalyticAt ℝ (fun y => (addEquiv s p y).1) x := analyticAt_fst.comp hE
  have h2 : AnalyticAt ℝ (fun y => (addEquiv s p y).2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp hE)
  have h3 : AnalyticAt ℝ (fun y => (addEquiv s p y).2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hE))
  have h4 : AnalyticAt ℝ (fun y => (addEquiv s p y).2.2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hE)))
  have h5 : AnalyticAt ℝ (fun y => (addEquiv s p y).2.2.2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp hE))))
  have h6 : AnalyticAt ℝ (fun y => (addEquiv s p y).2.2.2.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp hE))))
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem stOfAdd_analytic {x : Space (addDim s p)} (hx : addInner x ≠ 0) :
    AnalyticAt ℝ (stOfAdd (s := s) (p := p)) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := addEquiv_coord_analytic (s := s) (p := p) x
  refine stPoint_analytic (h2.sub h1) h5 ?_
  exact slowActionParameter_analytic (fun l => analyticAt_pi_iff.mp h6 l)
    (fun j => analyticAt_pi_iff.mp h4 j) h3 ((h2.sub h1).div h1 hx)

theorem stOfAdd_withInput (x : Space (addDim s p)) (y : ℝ) :
    stOfAdd (addWithInput x y) = Fin.snoc (Fin.init (stOfAdd x)) y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := addPoint_blocks (addInner x) (addOuter x) (addDelta x)
    (addAmp x) y (addParam x)
  unfold stOfAdd
  rw [stPoint_snoc]
  unfold addWithInput
  rw [h1, h2, h3, h4, h5, h6]

theorem stOfAdd_input (x : Space (addDim s p)) : stOfAdd x (Fin.last _) = addInput x :=
  (stPoint_init _ _ _).2.1

end OfAdd

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The raw stable kernel arguments from the inner, outer and input endpoint readings. -/
def stKargs (Fm : SimpleNonzeroForm N) (σ B : ℝ) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lgl zl lgh zh lgi zi : ℝ) : Space (StDim N + 1 + 1) :=
  stOfAdd (nzKargs Fm σ B C O lgl zl lgh zh lgi zi)

theorem stKargs_out (Fm : SimpleNonzeroForm N) (σ B : ℝ) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lgl zl lgh zh lgi zi zl' zh' : ℝ) :
    stKargs Fm σ B C O lgl zl lgh zh lgi zi = stKargs Fm σ B C O lgl zl' lgh zh' lgi zi := by
  unfold stKargs; rw [nzKargs_out Fm σ B C O lgl zl lgh zh lgi zi zl' zh']

theorem stKargs_in (Fm : SimpleNonzeroForm N) (σ B : ℝ) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lgl zl lgh zh lgi zi zi' : ℝ) :
    stKargs Fm σ B C O lgl zl lgh zh lgi zi' =
      Fin.snoc (Fin.init (stKargs Fm σ B C O lgl zl lgh zh lgi zi)) (Fm.lin (zArgLg N C O lgi zi')) := by
  unfold stKargs; rw [nzKargs_in, stOfAdd_withInput]

theorem stKargs_input (Fm : SimpleNonzeroForm N) (σ B : ℝ) (C : Space N.profiles.count)
    (O : Space N.factor.ordinaryCount) (lgl zl lgh zh lgi zi : ℝ) :
    stKargs Fm σ B C O lgl zl lgh zh lgi zi (Fin.last _) = Fm.lin (zArgLg N C O lgi zi) := by
  unfold stKargs; rw [stOfAdd_input]; unfold nzKargs
  exact (addPoint_blocks _ _ _ _ _ _).2.2.2.2.1

end Hilbert16.BoxKernels
