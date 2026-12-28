import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.WeightedCurveJets
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Exact real frame jets of the old central representative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped ContDiff Topology

theorem iteratedFDeriv_compLinear_on_open
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E →L[ℝ] V) {f : V → W} {U : Set V} {x : E} (openU : IsOpen U)
    (inside : L x ∈ U) {a : ℕ} (smooth : ContDiffOn ℝ a f U) :
    iteratedFDeriv ℝ a (f ∘ L) x =
      (iteratedFDeriv ℝ a f (L x)).compContinuousLinearMap (fun _ => L) := by
  let cut := L ⁻¹' U
  have openCut : IsOpen cut := openU.preimage L.continuous
  have nearF := smooth.contDiffAt (openU.mem_nhds inside)
  have nearPull : ContDiffAt ℝ a (f ∘ L) x := nearF.comp x L.contDiff.contDiffAt
  have membership : x ∈ cut := inside
  have pulled := L.iteratedFDerivWithin_comp_right smooth openU.uniqueDiffOn openCut.uniqueDiffOn inside
    (i := a) le_rfl
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv openCut.uniqueDiffOn nearPull membership,
    iteratedFDerivWithin_eq_iteratedFDeriv openU.uniqueDiffOn nearF inside] at pulled

/-- The restriction of a complex representative to its real slice carries exactly
its independent real-coordinate jets. Source: `04-calculus.tex:90–109,356–402`. -/
theorem realIndependentJets_of_germ {d a : ℕ} {f : ComplexSpace d → ℂ} {g : Space d → ℝ}
    {x : Space d} {U : Set (ComplexSpace d)} (openU : IsOpen U)
    (inside : complexifyLinear d x ∈ U) (fsmooth : ContDiffOn ℝ a f U)
    (gsmooth : ContDiffAt ℝ a g x)
    (aligned : f ∘ complexifyLinear d =ᶠ[𝓝 x] Complex.ofReal ∘ g) (word : Fin a → Fin d) :
    complexIndependentJet (List.ofFn (fun j => (word j, false))) f (complexifyLinear d x) =
      (iteratedFDeriv ℝ a g x (fun j => (realFrame d).vec (word j)) : ℂ) := by
  let L := complexifyLinear d
  have pulled := iteratedFDeriv_compLinear_on_open L openU inside fsmooth
  have realized := Complex.ofRealCLM.iteratedFDeriv_comp_left gsmooth (i := a) le_rfl
  have eq := (Filter.EventuallyEq.iteratedFDeriv ℝ aligned a).eq_of_nhds
  change iteratedFDeriv ℝ a (f ∘ L) x = iteratedFDeriv ℝ a (⇑Complex.ofRealCLM ∘ g) x at eq
  rw [pulled, realized] at eq
  have dirs (j : Fin a) : L ((realFrame d).vec (word j)) =
      (complexFrame d).vec (word j, false) := by
    funext l
    by_cases h : l = word j <;> simp [L, complexifyLinear_apply, complexify, realFrame, complexFrame, h]
  have scalarJet (slots : List (ComplexDerivativeSlot d)) :
      complexIndependentJet slots f = dirJet (slots.map (complexFrame d).vec) f := by
    induction slots with
    | nil => rfl
    | cons l slots ih => simp only [complexIndependentJet, List.map_cons, dirJet, ih, complexFrame]
  rw [scalarJet, dirJet_ofFn openU fsmooth (complexFrame d).vec _ le_rfl inside]
  have evaluated := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin a => Space d) ℂ =>
    D (fun j => (realFrame d).vec (word j))) eq
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, Complex.ofRealCLM_apply, dirs] using evaluated

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the actual real mark, the old central representative reads every real
frame derivative of the old field. Source: `04-calculus.tex:90–109,356–402,943–967`. -/
theorem realCentralIndependentJets (X : RealPacketField Tag F n b) {x : Space (n + k)}
    (inside : x ∈ X.core.realDomain)
    (r : RepresentativeAt X.core.central (X.core.realLift x) (complexifyLinear (n + k) x))
    {a : ℕ} (word : Fin a → Fin (n + k)) :
    complexIndependentJet (List.ofFn (fun j => (word j, false))) (X.core.central.value r.representative)
      (complexifyLinear (n + k) x) =
      (iteratedFDeriv ℝ a X.value x (fun j => (realFrame (n + k)).vec (word j)) : ℂ) := by
  obtain ⟨U, openU, hit, read⟩ := X.core.realLift_locally_fixed x inside
  have nearCentral := (complexifyLinear (n + k)).continuous.continuousAt.eventually
    ((X.core.central.domain_open r.representative).mem_nhds r.contains)
  have aligned : (X.core.central.value r.representative) ∘ complexifyLinear (n + k) =ᶠ[𝓝 x]
      Complex.ofReal ∘ X.value := by
    filter_upwards [openU.mem_nhds hit, nearCentral] with y hyU central
    obtain ⟨hy, lift⟩ := read y hyU
    let s := X.core.realCentral y hy
    have same := X.core.central.overlap r.representative s.representative
      (r.same_lift.trans (lift.symm.trans s.same_lift.symm)) ⟨central, s.contains⟩
    exact same.trans (X.actual y hy)
  exact realIndependentJets_of_germ (X.core.central.domain_open r.representative) r.contains
    ((X.core.central.smooth r.representative).of_le (by simp)) (X.analytic _ inside).contDiffAt aligned word

/-- At the matching real mark, the selected first-band zero prefix reads the
actual central representative’s independent jet. Source: `04-calculus.tex:90–109,839–855,943–967`. -/
theorem firstBandRaw_centralJet (X : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation X.core T)
    (sign : Bool) {z : ℂ} {x : Space (n + k)}
    (admitted : z ∈ E.domain sign (PacketLabel.root m))
    (input : T.input z = complexifyLinear (n + k) x)
    (mark : E.lift sign X.core.firstBand = X.core.realLift x)
    (s : RepresentativeAt X.core.central (X.core.realLift x) (complexifyLinear (n + k) x))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign (PacketLabel.root m)).jet word z =
      complexIndependentJet word (X.core.central.value s.representative) (complexifyLinear (n + k) x) := by
  let C := X.core
  let f := C.raw sign (PacketLabel.root m)
  let y := complexifyLinear (n + k) x
  have atRoot (j : Fin (m + 1)) (h : j = 0) : (⟨j, 0⟩ : PacketLabel m) = PacketLabel.root m := by
    subst j
    unfold PacketLabel.root
    congr 1
    funext l
    exact Fin.elim0 l
  have label := atRoot C.firstBand.castSucc (Fin.ext C.firstBand_zero)
  have rawMark : (E.raw sign (PacketLabel.root m)).lift = C.realLift x := by
    rw [← label, E.raw_lift]
    exact mark
  obtain ⟨r, jets⟩ := (E.raw sign (PacketLabel.root m)).sample_representative admitted
  have rInside : y ∈ f.domain r.representative :=
    (congrArg (fun v => v ∈ f.domain r.representative) input).mp r.contains
  have germ : f.value r.representative =ᶠ[𝓝 y] C.central.value s.representative := by
    filter_upwards [(f.domain_open _).mem_nhds rInside,
      (C.central.domain_open _).mem_nhds s.contains] with v hr hs
    exact C.root_identity sign (C.realLift x) v
      ⟨r.representative, hr, r.same_lift.trans rawMark⟩ ⟨s.representative, hs, s.same_lift⟩
  have sameInput := congrArg (complexIndependentJet word (f.value r.representative)) input
  exact ((jets word).trans sameInput).trans (complexIndependentJet_eventuallyEq germ word).self_of_nhds

/-- The old packet coordinate corresponding to a source–unknown frame slot.
It inserts the unknown ordinary variables immediately before the free inputs.
Source: `04-calculus.tex:675–687,839–855`. -/
def squareOldIndex (n k q : ℕ) : Fin ((n + k) + q) → Fin ((n + q) + k) :=
  Fin.addCases (Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd q i)) (Fin.natAdd (n + q)))
    (fun i => Fin.castAdd k (Fin.natAdd n i))

theorem squareRealProjection_frame (n k q : ℕ) (j : Fin ((n + k) + q)) :
    squareRealProjection n k q ((realFrame ((n + k) + q)).vec j) =
      (realFrame ((n + q) + k)).vec (squareOldIndex n k q j) := by
  let toBefore : Fin ((n + q) + k) → Fin ((n + k) + q) := Fin.addCases
    (Fin.addCases (fun i : Fin n => Fin.castAdd q (Fin.castAdd k i)) (Fin.natAdd (n + k)))
    (fun i : Fin k => Fin.castAdd q (Fin.natAdd n i))
  have equivalent (i : Fin ((n + q) + k)) : toBefore i = j ↔ i = squareOldIndex n k q j := by
    refine Fin.addCases (Fin.addCases (fun h => ?_) (fun h => ?_)) (fun h => ?_) i <;>
      refine Fin.addCases (Fin.addCases (fun s => ?_) (fun s => ?_)) (fun s => ?_) j <;>
      simp only [toBefore, squareOldIndex, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd] <;> omega
  funext i
  change (Pi.single j (1 : ℝ) : Space ((n + k) + q)) (toBefore i) =
    (Pi.single (squareOldIndex n k q j) (1 : ℝ) : Space ((n + q) + k)) i
  have reverse : j = toBefore i ↔ squareOldIndex n k q j = i :=
    eq_comm.trans ((equivalent i).trans eq_comm)
  simp only [Pi.single_apply, equivalent i, reverse]

/-- The real square's independent jets are exactly the actual old central jets with
their variables in the old chart order. Source: `04-calculus.tex:675–687,839–855,943–967`. -/
theorem squareRealEquation_frameJet {q : ℕ} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} (S : RealSquarePacketSystem P)
    {z : Space ((n + k) + q)} (inside : z ∈ squareRealDomain S) (i : Fin q)
    (r : RepresentativeAt (S.field i).core.central
      ((S.field i).core.realLift (squareRealProjection n k q z))
      (complexifyLinear ((n + q) + k) (squareRealProjection n k q z)))
    {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
    (iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) i : ℂ) =
      complexIndependentJet (List.ofFn (fun j => (squareOldIndex n k q (word j), false)))
        ((S.field i).core.central.value r.representative)
        (complexifyLinear ((n + q) + k) (squareRealProjection n k q z)) := by
  let L := squareRealProjection n k q
  let slot := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have room : L z ∈ (S.field i).core.realDomain := mem_iInter.mp inside.2 i
  have read : slot ∘ S.equation = (S.field i).value ∘ L := by
    funext w
    let y : Space (n + k) := fun j => w (Fin.castAdd q j)
    let x : Space q := fun j => w (Fin.natAdd (n + k) j)
    have split : Fin.append y x = w := by
      funext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [y, x]
    rw [← split]
    change S.equation (Fin.append y x) i = (S.field i).value (squareRealProjection n k q (Fin.append y x))
    rw [squareRealProjection_append]
    exact S.equation_append y x i
  have vecJet := slot.iteratedFDeriv_comp_left (squareRealEquation_analytic S z inside).contDiffAt
    (i := a) le_rfl
  have scalarSmooth : ContDiffOn ℝ a (S.field i).value (S.field i).core.realDomain :=
    fun _ hx => ((S.field i).analytic _ hx).contDiffAt.contDiffWithinAt
  have scalarJet := iteratedFDeriv_compLinear_on_open L (S.field i).core.realDomain_open room scalarSmooth
  rw [read, scalarJet] at vecJet
  have evaluate := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin a => Space ((n + k) + q)) ℝ =>
    D (fun j => (realFrame ((n + k) + q)).vec (word j))) vecJet
  rw [realCentralIndependentJets (S.field i) room r (fun j => squareOldIndex n k q (word j))]
  exact congrArg Complex.ofReal (by
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, ContinuousLinearMap.proj_apply,
      L, slot, squareRealProjection_frame] using evaluate.symm)

/-- At the matching input and mark, the selected first-band root raw supplies
the exact real square frame derivative. Source: `04-calculus.tex:90–109,839–855,943–967`. -/
theorem squareRealEquation_frameJet_eq_raw {q : ℕ} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} (S : RealSquarePacketSystem P)
    {z : Space ((n + k) + q)} (inside : z ∈ squareRealDomain S) (i : Fin q)
    {R : PacketRequest m (n + q) k (Fin.append b u)} {T : PacketTest F (n + q) (Fin.append b u) R}
    (E : PacketEvaluation (S.field i).core T) (sign : Bool) {s : ℂ}
    (admitted : s ∈ E.domain sign (PacketLabel.root m))
    (input : T.input s = complexifyLinear ((n + q) + k) (squareRealProjection n k q z))
    (mark : E.lift sign (S.field i).core.firstBand =
      (S.field i).core.realLift (squareRealProjection n k q z))
    {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
    (iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) i : ℂ) =
      (E.raw sign (PacketLabel.root m)).jet
        (List.ofFn (fun j => (squareOldIndex n k q (word j), false))) s := by
  let C := (S.field i).core
  have room : squareRealProjection n k q z ∈ C.realDomain := mem_iInter.mp inside.2 i
  let rep := C.realCentral _ room
  exact (squareRealEquation_frameJet S inside i rep word).trans
    (firstBandRaw_centralJet (S.field i) E sign admitted input mark rep _).symm

#print axioms iteratedFDeriv_compLinear_on_open
#print axioms realIndependentJets_of_germ
#print axioms realCentralIndependentJets
#print axioms firstBandRaw_centralJet
#print axioms squareRealProjection_frame
#print axioms squareRealEquation_frameJet
#print axioms squareRealEquation_frameJet_eq_raw

end Hilbert16.CleanRoom
