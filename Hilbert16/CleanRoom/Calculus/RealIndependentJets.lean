import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.WeightedCurveJets
/-! # Exact real frame jets of the old central representative -/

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

end Hilbert16.CleanRoom
