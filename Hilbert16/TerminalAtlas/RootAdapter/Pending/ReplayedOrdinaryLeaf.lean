import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FrameMaps.OrdinaryFunctionDomainPreparation
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
/-! # Projecting ordinary leaves of the retained formula

An ordinary leaf retains its germ and evaluates at the recovered ordinary
coordinates of the expanded chart. The prepared source stays on the
carrier's free room.
Source: `04-calculus.tex:185–241,1121–1133`, `11-counting.tex:853–871`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Refinement
open scoped Topology

/-- Project the same ordinary germ onto the retained coordinates. A
neighborhood of the base point suffices for the source packet, and the
pulled-back real and holomorphic functions stay literal.
Source: `04-calculus.tex:185–241,1121–1133`, `11-counting.tex:853–871`. -/
theorem exists_projectedOrdinaryInput
    {n n' : ℕ} {b : Space n} {b' : Space n'}
    (ord : Fin n ↪ Fin n') (base : b' ∘ ord = b)
    {g : Space n → ℝ} {G : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hg : AnalyticAt ℝ g b) (op : IsOpen U) (atBase : (fun i => (b i : ℂ)) ∈ U)
    (hol : AnalyticOnNhd ℂ G U)
    (germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)) :
    ∃ I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n' b',
      I.value = (fun z => G (z ∘ ord)) ∧ I.realValue = (fun t => g (t ∘ ord)) ∧
      I.domain ⊆ (fun z : ComplexSpace n' => z ∘ ord) ⁻¹' U := by
  let realProject : Space n' →L[ℝ] Space n := coordinateSelector ord
  let complexProject : ComplexSpace n' →L[ℂ] ComplexSpace n := coordinateSelector ord
  let realPart : ComplexSpace n → Space n := fun z i => (z i).re
  have realPart_cont : Continuous realPart :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  obtain ⟨V,hV,hVopen,hbV⟩ := mem_nhds_iff.mp
    (show {t : Space n | G (fun i => (t i : ℂ)) = (g t : ℂ)} ∈ 𝓝 b from germ)
  let W := complexProject ⁻¹' (U ∩ realPart ⁻¹' V)
  have oldReal : realProject b' = b := base
  have oldComplex : complexProject (fun j => (b' j : ℂ)) = fun i => (b i : ℂ) :=
    funext fun i => congrArg Complex.ofReal (congrFun base i)
  have contains : (fun j => (b' j : ℂ)) ∈ W := by
    change complexProject (fun j => (b' j : ℂ)) ∈ U ∩ realPart ⁻¹' V
    rw [oldComplex]
    refine ⟨atBase,?_⟩
    change (fun j => ((b j : ℂ)).re) ∈ V
    simpa only [Complex.ofReal_re] using hbV
  let I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input n' b' :=
    { domain := W
      isOpen := (op.inter (hVopen.preimage realPart_cont)).preimage complexProject.continuous
      contains := contains
      value := G ∘ complexProject
      analytic := fun z hz => (hol _ hz.1).comp (complexProject.analyticAt z)
      realValue := g ∘ realProject
      realAnalytic := by
        have h : AnalyticAt ℝ g (realProject b') := by rwa [oldReal]
        exact h.comp (realProject.analyticAt b')
      real_eq := by
        intro t ht
        have inV : realPart (complexProject (fun j => (t j : ℂ))) ∈ V := ht.2
        have realEmbedding : realPart (complexProject (fun j => (t j : ℂ))) = realProject t := by
          funext i
          simp only [realPart,complexProject,realProject,coordinateSelector_apply,Complex.ofReal_re]
        have hProjected : realProject t ∈ V :=
          Eq.mp (congrArg (fun z : Space n => z ∈ V) realEmbedding) inV
        have complexEmbedding :
            complexProject (fun j => (t j : ℂ)) = fun i => (realProject t i : ℂ) := by
          funext i
          simp only [complexProject,realProject,coordinateSelector_apply]
        change G (complexProject (fun j => (t j : ℂ))) = (g (realProject t) : ℂ)
        rw [complexEmbedding]
        exact hV hProjected }
  exact ⟨I,rfl,rfl,fun _ hz => hz.1⟩

/-- Install the projected ordinary germ on the actual refined carrier. The
function and its room are chosen before the chart.
Its source keeps the carrier's free room and provides its own prepared
evaluation map and data. The old and refined terminal arrays agree.
Source: `04-calculus.tex:185–241,1121–1133`, `11-counting.tex:853–871`. -/
theorem exists_projectedAnalyticLeaf
    {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {old : RealPacketField Tag F n b} {B : PacketRegimeWitness old.core}
    {S : FlagSaturation (packetOrdinaryFlag old.core B)} {free : Fin k ↪o Fin S.freeCount}
    {C : RealFlagCoordinates F n b}
    {Y : PacketCore Tag F n b} {g : Space n → ℝ} {G : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} {hg : AnalyticAt ℝ g b} {op : IsOpen U}
    {atBase : (fun i => (b i : ℂ)) ∈ U} {hol : AnalyticOnNhd ℂ G U}
    {germ : ∀ᶠ t in 𝓝 b, G (fun i => (t i : ℂ)) = (g t : ℂ)}
    (base : ordinary S S.flag.ordinaryLimit = b)
    (source : RootExpression.ordinary g G hg Y) :
    ∃ I : Hilbert16.OrdinaryPacketPackages.FunctionSource.Input S.ordinaryCount S.flag.ordinaryLimit,
      ∀ {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
        (P : RealPacketField T S.signature S.ordinaryCount S.flag.ordinaryLimit), ∃ f : RootExpression D,
      f.built (I.core P) ∧
      (∀ x ∈ (I.core P).realDomain, (I.core P).realFunction x = (f.eval x : ℂ)) ∧
      (∀ x, f.eval x = (RootExpression.analytic (C := C) g G U hg op atBase hol germ).eval
        (project S free x)) ∧
      Terminal S Y.toPacketAtlas (I.core P).toPacketAtlas ∧
      (match f with
      | .analytic gf Gf Uf .. =>
          gf = g ∘ ordinary S ∧ Gf = (fun z => G (z ∘ S.retainedOrdinary)) ∧
            Uf = (fun z => z ∘ S.retainedOrdinary) ⁻¹' U
      | _ => False) := by
  obtain ⟨I,hValue,hReal,hInside⟩ :=
    exists_projectedOrdinaryInput S.retainedOrdinary base hg op atBase hol germ
  refine ⟨I,fun {D} P => ?_⟩
  let pull : ComplexSpace S.ordinaryCount →L[ℂ] ComplexSpace n :=
    coordinateSelector S.retainedOrdinary
  have projectBase : pull (fun j => (S.flag.ordinaryLimit j : ℂ)) = fun i => (b i : ℂ) :=
    funext fun i => congrArg Complex.ofReal (congrFun base i)
  let V := pull ⁻¹' U
  have vopen : IsOpen V := op.preimage pull.continuous
  have atV : (fun i => (S.flag.ordinaryLimit i : ℂ)) ∈ V := by
    change pull (fun i => (S.flag.ordinaryLimit i : ℂ)) ∈ U
    rwa [projectBase]
  have vhol : AnalyticOnNhd ℂ (G ∘ pull) V :=
    fun z hz => (hol _ hz).comp (pull.analyticAt z)
  have realValue : I.realValue = g ∘ ordinary S := hReal.trans (by
    funext t
    simp only [Function.comp_apply,ordinary]
    exact congrArg g (funext fun j => (coordinateSelector_apply S.retainedOrdinary t j).symm))
  have vreal : AnalyticAt ℝ (g ∘ ordinary S) S.flag.ordinaryLimit := by
    rw [← realValue]
    exact I.realAnalytic
  have tends : Tendsto (ordinary S) (𝓝 S.flag.ordinaryLimit) (𝓝 b) := by
    simpa only [base] using (ordinary S).continuous.tendsto S.flag.ordinaryLimit
  have vgerm : ∀ᶠ t in 𝓝 S.flag.ordinaryLimit,
      (G ∘ pull) (fun i => (t i : ℂ)) = ((g ∘ ordinary S) t : ℂ) :=
    tends.eventually germ
  let f : RootExpression D := .analytic (g ∘ ordinary S) (G ∘ pull) V vreal vopen atV vhol vgerm
  have sourceQ := Hilbert16.FrameMaps.ordinaryFunctionSourceField_construction P I
  have ordQ : RootExpression.ordinary I.realValue I.value I.realAnalytic (I.core P) := by
    obtain ⟨_,_,_,central,_,zero,other,_⟩ := sourceQ.1
    exact ⟨central,zero,other⟩
  have after : RootExpression.ordinary (g ∘ ordinary S) (G ∘ pull) vreal (I.core P) := by
    have value : I.value = G ∘ pull := hValue
    simpa only [realValue,value] using ordQ
  refine ⟨f,⟨after,?_⟩,?_,?_,terminal_of_ordinary_pullback base source after,⟨rfl,rfl,rfl⟩⟩
  · intro r x hx
    exact hInside hx.2
  · intro x hx
    rw [I.core_realFunction P x hx]
    exact congrArg Complex.ofReal (congrFun hReal _)
  · intro x
    change g (ordinary S (packetOrdinaryInput x)) = g (packetOrdinaryInput (project S free x))
    congr 1
    funext i
    simp only [ordinary,coordinateSelector_apply,packetOrdinaryInput,project,Fin.append_left]

#print axioms exists_projectedOrdinaryInput
#print axioms exists_projectedAnalyticLeaf

end Hilbert16.CleanRoom.Joint
