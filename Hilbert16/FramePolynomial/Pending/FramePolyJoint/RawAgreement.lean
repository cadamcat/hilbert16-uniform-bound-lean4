import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChainFactors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# The Leibniz expansion of the actual polynomial raw evaluation

Source: 04-calculus.tex:245–313,433–442.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Agreement of all jets on an open set gives agreement of both defect directions. -/
theorem liftedDefect_congr_on_open {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ input) (V₂ : LiftedEvaluation g₂ D₂ input)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ (u : List (ComplexDerivativeSlot d)), ∀ w ∈ U, V₁.jet u w = V₂.jet u w)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect V₁ word direction z = liftedDefect V₂ word direction z := by
  cases direction with
  | independent a =>
    change V₁.jet ((a, true) :: word) z - Complex.I * V₁.jet ((a, false) :: word) z =
      V₂.jet ((a, true) :: word) z - Complex.I * V₂.jet ((a, false) :: word) z
    rw [hjet _ z hz, hjet _ z hz]
  | path =>
    have heq : V₁.jet word =ᶠ[𝓝 z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hjet word w hw
    change fderiv ℝ (V₁.jet word) z Complex.I - Complex.I * fderiv ℝ (V₁.jet word) z 1 =
      fderiv ℝ (V₂.jet word) z Complex.I - Complex.I * fderiv ℝ (V₂.jet word) z 1
    rw [heq.fderiv_eq]

section Overlay

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) (T : PacketTest F n b O)
  (context : PacketEvaluation C (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e, PacketEvaluation (A.core e)
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e, (source e).lift = context.lift)
  (sign : Bool) (j : Fin m) (P : Space j.val → Prop) {region : Set ℂ}
  (E_in : ∀ e β, P β → LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩)
    region T.input)
  (hL : ∀ e β hβ, (E_in e β hβ).lift = context.lift sign j)
  (α : Space j.val)
  (hπ : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β)

/-- The covered raw evaluation and a polynomial evaluation on the same open domain have identical jets.
Source: 04-calculus.tex:95–109,245–313. -/
theorem framePolyOverlay_raw_jet (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∈ region)
    (hout : z ∈ (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).domain
      sign ⟨j.castSucc, α⟩) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).raw
      sign ⟨j.castSucc, α⟩).jet word z =
      (polyRawScopedEval A sign j.castSucc T region
        (context.lift sign j) P E_in hL p α hπ).1.jet word z := by
  let E := framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands
  let V := polyRawScopedEval A sign j.castSucc T region
    (context.lift sign j) P E_in hL p α hπ
  have hfun : (framePolyCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hlift : (E.raw sign ⟨j.castSucc, α⟩).lift = V.1.lift := by
    rw [V.2, E.raw_lift sign j α]
    rfl
  exact liftedEvaluation_jet_agree_fun hfun (E.raw sign ⟨j.castSucc, α⟩) V.1 hlift rfl z
    hout hz word

/-- The actual frame-polynomial defect is the finite chain expansion in the input defects.
Source: 04-calculus.tex:245–313,433–442. -/
theorem framePolyOverlay_raw_defect (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) (opened : IsOpen region)
    (hz : z ∈ region) (inside : z ∈ (T.geometry.room sign j).domain)
    (hout : z ∈ (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).domain
      sign ⟨j.castSucc, α⟩) :
    liftedDefect ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).raw
      sign ⟨j.castSucc, α⟩) word direction z =
      ((polyChainFactors A sign j T (context.lift sign j) P E_in hL p α hπ word).map
        fun t => chainValue A sign j T P E_in t direction z).sum := by
  let V := polyRawScopedEval A sign j.castSucc T region
    (context.lift sign j) P E_in hL p α hπ
  have op := (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).domain_open
    sign ⟨j.castSucc, α⟩
  have hdef := liftedDefect_congr_on_open
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).raw
      sign ⟨j.castSucc, α⟩) V.1 (opened.inter op) ⟨hz,hout⟩
    (fun u z hz => framePolyOverlay_raw_jet A p R X O hsrc hXO hRO T context source bands
      sign j P E_in hL α hπ u z hz.1 hz.2) word direction
  exact hdef.trans (polyChainFactors_exact A sign j T (context.lift sign j) P E_in hL
    opened direction z hz inside p α hπ word)

end Overlay

end Hilbert16.FramePolynomial
