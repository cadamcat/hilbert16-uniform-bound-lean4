import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The analytic domain retained by an ordinary function source

The central functions of the stored source identify the same ordinary
function on their complex rooms. A slice through an admissible free input
therefore gives a holomorphic neighborhood of each real ordinary point.
The neighborhood may depend on that point.
Source: 04-calculus.tex:95–109,210–241,623–652.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The full open analytic locus of the same retained ordinary function. -/
def ordinarySourceAnalyticDomain {n : ℕ} (G : ComplexSpace n → ℂ) :
    Set (ComplexSpace n) := {z | AnalyticAt ℂ G z}

private lemma complexify_append {n k : ℕ} (t : Space n) (w : Space k) :
    (fun j => ((Fin.append t w j : ℝ) : ℂ)) =
      Fin.append (fun i => (t i : ℂ)) (fun i => (w i : ℂ)) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private lemma append_left_coord {n k : ℕ} (z : ComplexSpace n) (cw : ComplexSpace k) :
    (fun i => Fin.append z cw (Fin.castAdd k i)) = z := by
  ext i
  simp only [Fin.append_left]

private lemma append_analyticAt {n k : ℕ} (cw : ComplexSpace k) (zt : ComplexSpace n) :
    AnalyticAt ℂ (fun z => Fin.append z cw) zt := by
  refine AnalyticAt.pi (fun j => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 : (fun z : ComplexSpace n => Fin.append z cw (Fin.castAdd k i)) = fun z => z i := by
      ext z; rw [Fin.append_left]
    rw [h1]
    exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt zt
  · have h2 : (fun z : ComplexSpace n => Fin.append z cw (Fin.natAdd n i)) = fun _ => cw i := by
      ext z; rw [Fin.append_right]
    rw [h2]
    exact analyticAt_const

private lemma analytic_comp_slice {n k : ℕ} (F : ComplexSpace (n + k) → ℂ)
    (cw : ComplexSpace k) (zt : ComplexSpace n)
    (hF : AnalyticAt ℂ F (Fin.append zt cw))
    (hι : AnalyticAt ℂ (fun z => Fin.append z cw) zt) :
    AnalyticAt ℂ (fun z => F (Fin.append z cw)) zt :=
  AnalyticAt.comp (f := fun z => Fin.append z cw) (x := zt) hF hι

/- Choose one admissible free input from Q.data.regime.point 0. For each
ordinary t in Q.ordinaryDomain, the product-domain identity admits append t w.
Its actual central representative is holomorphic near complexify(append t w).
Pull back that representative along z ↦ append z (complexify w); the stored
central identity identifies this local function with G. At the real point,
the stored value identity and Q.actual give G(complexify t) = g t. -/
/-- The same stored ordinary function is holomorphic near every point of the
source's real ordinary domain, and has its prescribed real values there.
Source: 04-calculus.tex:95–109,210–241,623–652. -/
theorem ordinaryFunctionSource_analytic_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} {U : Set (ComplexSpace n)}
    {G : ComplexSpace n → ℂ} {g : Space n → ℝ} {hg : AnalyticAt ℝ g b}
    (construction : OrdinaryFunctionSourceConstruction P U G g hg Q) :
    IsOpen (ordinarySourceAnalyticDomain G) ∧
      AnalyticOnNhd ℂ G (ordinarySourceAnalyticDomain G) ∧
      ∀ t ∈ Q.core.ordinaryDomain,
        (fun j => (t j : ℂ)) ∈ ordinarySourceAnalyticDomain G ∧
          G (fun j => (t j : ℂ)) = (g t : ℂ) := by
  refine ⟨isOpen_analyticAt ℂ G, fun z hz => hz, fun t ht => ?_⟩
  have hpacket := construction.1
  obtain ⟨_, _, hval, hcent, _⟩ := hpacket
  let p0 := Q.data.regime.point 0
  have hp0 : p0 ∈ Q.core.realDomain := Q.data.regime.admissible 0
  have hp0_prod := (Q.core.real_domain_product p0).1 hp0
  let w : Space k := fun j => p0 (Fin.natAdd n j)
  have hw : w ∈ Q.core.freeDomain := hp0_prod.2
  let x : Space (n + k) := Fin.append t w
  have hx : x ∈ Q.core.realDomain := by
    rw [Q.core.real_domain_product]
    constructor
    · convert ht using 1
      ext j; exact Fin.append_left t w j
    · convert hw using 1
      ext j; exact Fin.append_right t w j
  let rc := Q.core.realCentral x hx
  let rep := rc.representative
  have hdom_open : IsOpen (Q.core.central.domain rep) := Q.core.central.domain_open rep
  let zt : ComplexSpace n := fun j => (t j : ℂ)
  let cw : ComplexSpace k := fun j => (w j : ℂ)
  have hzx : (fun j => (x j : ℂ)) = Fin.append zt cw := complexify_append t w
  have hcontains : Fin.append zt cw ∈ Q.core.central.domain rep := by
    rw [← hzx]
    exact rc.contains
  have hval_at_x : Q.value x = g t := by
    have h1 := hval x hx
    have h2 : (fun i => x (Fin.castAdd k i)) = t := by
      ext i; exact Fin.append_left t w i
    rw [h2] at h1
    exact h1
  have hG_val : G zt = (g t : ℂ) := by
    have hact := Q.actual x hx
    rw [hval_at_x] at hact
    have hcent_val := hcent rep (fun j => (x j : ℂ)) rc.contains
    have hcoord : (fun i => (fun j => (x j : ℂ)) (Fin.castAdd k i)) = zt := by
      ext i
      change ((x (Fin.castAdd k i) : ℝ) : ℂ) = zt i
      dsimp [x, zt]
      rw [Fin.append_left]
    rw [hcoord] at hcent_val
    rw [← hcent_val]
    exact hact
  have hhol : AnalyticOnNhd ℂ (Q.core.central.value rep) (Q.core.central.domain rep) :=
    Q.core.central_holomorphic rep
  have hF_at : AnalyticAt ℂ (Q.core.central.value rep) (Fin.append zt cw) :=
    hhol (Fin.append zt cw) hcontains
  have hι : AnalyticAt ℂ (fun z => Fin.append z cw) zt :=
    append_analyticAt cw zt
  have hcomp : AnalyticAt ℂ (fun z => Q.core.central.value rep (Fin.append z cw)) zt :=
    analytic_comp_slice (Q.core.central.value rep) cw zt hF_at hι
  have hnhd : {z | Fin.append z cw ∈ Q.core.central.domain rep} ∈ nhds zt :=
    hι.continuousAt.preimage_mem_nhds (hdom_open.mem_nhds hcontains)
  have heq : Filter.EventuallyEq (nhds zt) (fun z => Q.core.central.value rep (Fin.append z cw)) G := by
    filter_upwards [hnhd] with z hz
    rw [hcent rep (Fin.append z cw) hz, append_left_coord z cw]
  have hG_an : AnalyticAt ℂ G zt := hcomp.congr heq
  exact ⟨hG_an, hG_val⟩

end Hilbert16.TerminalModels.TerminalRecipe
