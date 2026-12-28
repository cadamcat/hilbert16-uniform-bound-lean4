import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.JointUnknownJets
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.PacketDesign.DerivativeCore
import Hilbert16.Retest.FormalArray
/-! # The ordinary unknown jets of actual terminal coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter ContinuousLinearMap
open scoped Topology

variable {n q : ℕ}

private theorem jointReal_direction_analytic {f : ComplexSpace n × ComplexSpace q → ℂ}
    {z : ComplexSpace n × ComplexSpace q} (hf : AnalyticAt ℂ f z) (v : ComplexSpace n × ComplexSpace q) :
    AnalyticAt ℂ (fun x => fderiv ℝ f x v) z := by
  have hC : AnalyticAt ℂ (fun x => fderiv ℂ f x v) z :=
    ((apply ℂ ℂ v).analyticAt _).comp hf.fderiv
  have same : (fun x => fderiv ℝ f x v) =ᶠ[𝓝 z] fun x => fderiv ℂ f x v := by
    filter_upwards [hf.eventually_analyticAt] with x hx
    rw [hx.differentiableAt.fderiv_restrictScalars ℝ,coe_restrictScalars']
  exact hC.congr same.symm

/-- The selected independent unknown derivatives of a holomorphic
ordinary function remain holomorphic in both independent blocks. -/
theorem jointUnknownWirtingerJet_analytic {f : ComplexSpace n × ComplexSpace q → ℂ}
    {z : ComplexSpace n × ComplexSpace q} (hf : AnalyticAt ℂ f z) (word : List (Fin q)) :
    AnalyticAt ℂ (jointUnknownWirtingerJet word f) z := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
    exact analyticAt_const.mul ((jointReal_direction_analytic ih (0,Pi.single i 1)).sub
      (analyticAt_const.mul (jointReal_direction_analytic ih (0,Pi.single i Complex.I))))

/-- The actual unknown derivative of an ordinary terminal coefficient,
viewed as a holomorphic function of the full independent ordinary input. -/
def terminalUnknownJet (word : List (Fin q)) (f : ComplexSpace (n+q) → ℂ) : ComplexSpace (n+q) → ℂ :=
  fun z => jointUnknownWirtingerJet word (f ∘ ordinaryGraphEquiv n 0 q) ((ordinaryGraphEquiv n 0 q).symm z)

/-- The ordinary unknown jet is again an analytic coefficient near the
original ordinary input. -/
theorem terminalUnknownJet_analytic {f : ComplexSpace (n+q) → ℂ} {z : ComplexSpace (n+q)}
    (hf : AnalyticAt ℂ f z) (word : List (Fin q)) : AnalyticAt ℂ (terminalUnknownJet word f) z := by
  let e := ordinaryGraphEquiv n 0 q
  have compose : AnalyticAt ℂ (f ∘ e) (e.symm z) := hf.comp_of_eq (e.toContinuousLinearMap.analyticAt _) (e.apply_symm_apply z)
  exact (jointUnknownWirtingerJet_analytic compose word).comp (e.symm.toContinuousLinearMap.analyticAt z)

/-- The full ordinary jet is the unknown jet with the first independent
ordinary block fixed. -/
theorem terminalUnknownJet_append {f : ComplexSpace (n+q) → ℂ} {U : Set (ComplexSpace (n+q))}
    (opened : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (word : List (Fin q))
    (t : ComplexSpace n) (x : ComplexSpace q) (hx : Fin.append t x ∈ U) :
    terminalUnknownJet word f (Fin.append t x) = unknownWirtingerJet word (fun u => f (Fin.append t u)) x := by
  let e := ordinaryGraphEquiv n 0 q
  have append (z : ComplexSpace n × ComplexSpace q) : e z = Fin.append z.1 z.2 := by
    change ordinaryGraphInput (k := 0) z.1 z.2 = Fin.append z.1 z.2
    funext l
    have read := Fin.append_left (Fin.append (fun j : Fin n => z.1 (Fin.castAdd 0 j)) z.2)
      (fun j : Fin 0 => z.1 (Fin.natAdd n j)) l
    exact read.trans (congrArg (fun w : ComplexSpace n => Fin.append w z.2 l) (by funext i; rfl))
  have he : e (t,x) = Fin.append t x := append _
  have pair : e.symm (Fin.append t x : ComplexSpace (n+q)) = (t,x) := e.symm_apply_eq.mpr he.symm
  have domainOpen : IsOpen (e ⁻¹' U) := opened.preimage e.continuous
  have analytic : AnalyticOnNhd ℝ (f ∘ e) (e ⁻¹' U) := by
    intro z hz
    exact ((hf _ hz).restrictScalars (𝕜 := ℝ)).comp ((e.toContinuousLinearMap.restrictScalars ℝ).analyticAt z)
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ e) (e ⁻¹' U) := analytic.contDiffOn domainOpen.uniqueDiffOn
  change jointUnknownWirtingerJet word (f ∘ e) (e.symm (Fin.append t x : ComplexSpace (n+q))) = _
  rw [pair,jointUnknownWirtingerJet_restrict domainOpen smooth word t x (by change e (t,x) ∈ U; rwa [he])]
  have eq : (fun u => (f ∘ e) (t,u)) = fun u => f (Fin.append t u) := funext fun u => congrArg f (append (t,u))
  rw [eq]

variable {Tag : Type} {m k : ℕ} {F : FlagSignature m k} {b : Space (n+q)}
  {start : Fin (m+1)}

/-- A terminal raw representative's unknown jet is the ordinary jet of
its stored holomorphic leaf. Free coordinates are held fixed before
any graph substitution. -/
theorem LaterTailAtlas.terminal_unknownJet (V : LaterTailAtlas Tag F (n+q) b start)
    (sign : Bool) (ν : Space m) (valid : IsLaterTailLabel start (PacketLabel.leaf m ν))
    (r : (V.raw sign (PacketLabel.leaf m ν)).Representative) (v : ComplexSpace ((n+q)+k))
    (room : v ∈ (V.raw sign (PacketLabel.leaf m ν)).domain r)
    (ordinary : (fun l => v (Fin.castAdd k l)) ∈ (V.coefficient sign ν).domain) (word : List (Fin q)) :
    originalUnknownJet (V.raw sign (PacketLabel.leaf m ν)) r word v =
      terminalUnknownJet word (V.coefficient sign ν).value (fun l => v (Fin.castAdd k l)) := by
  let y := (ordinaryGraphPair v).1
  let x := (ordinaryGraphPair v).2
  let t : ComplexSpace n := fun l => y (Fin.castAdd k l)
  have inputEq : ordinaryGraphInput y x = v := ordinaryGraphInput_pair v
  have project (w : ComplexSpace q) : (fun l => ordinaryGraphInput y w (Fin.castAdd k l)) = Fin.append t w := by
    funext l
    exact Fin.append_left _ _ l
  have ordEq : Fin.append t x = fun l => v (Fin.castAdd k l) := by
    rw [← project x,inputEq]
  have inDomain : Fin.append t x ∈ (V.coefficient sign ν).domain := ordEq.symm ▸ ordinary
  have read := terminalUnknownJet_append (V.coefficient sign ν).domain_open (V.coefficient sign ν).analytic word t x inDomain
  rw [ordEq] at read
  rw [← inputEq,originalUnknownJet_value _ _ _ y x (inputEq.symm ▸ room),inputEq,read]
  have cont : Continuous (fun w : ComplexSpace q => ordinaryGraphInput y w) :=
    (ordinaryGraphEquiv n k q).continuous.comp (continuous_const.prodMk continuous_id)
  have first : IsOpen ((fun w : ComplexSpace q => ordinaryGraphInput y w) ⁻¹' (V.raw sign (PacketLabel.leaf m ν)).domain r) :=
    ((V.raw sign (PacketLabel.leaf m ν)).domain_open r).preimage cont
  have second : IsOpen ((fun w : ComplexSpace q => fun l => ordinaryGraphInput y w (Fin.castAdd k l)) ⁻¹'
      (V.coefficient sign ν).domain) :=
    (V.coefficient sign ν).domain_open.preimage (continuous_pi fun l => (continuous_apply _).comp cont)
  have hroom : ordinaryGraphInput y x ∈ (V.raw sign (PacketLabel.leaf m ν)).domain r := by rwa [inputEq]
  have hord : (fun l => ordinaryGraphInput y x (Fin.castAdd k l)) ∈ (V.coefficient sign ν).domain := by rwa [inputEq]
  have same : (fun w => (V.raw sign (PacketLabel.leaf m ν)).value r (ordinaryGraphInput y w)) =ᶠ[𝓝 x]
      fun w => (V.coefficient sign ν).value (Fin.append t w) := by
    filter_upwards [first.mem_nhds hroom,second.mem_nhds hord] with w hw ho
    exact (V.terminal_identity sign ν r _ valid hw ho).trans (congrArg (V.coefficient sign ν).value (project w))
  exact (unknownWirtingerJet_eventuallyEq same word).self_of_nhds

#print axioms terminalUnknownJet_analytic
#print axioms terminalUnknownJet_append
#print axioms LaterTailAtlas.terminal_unknownJet

end Hilbert16.Blueprint
