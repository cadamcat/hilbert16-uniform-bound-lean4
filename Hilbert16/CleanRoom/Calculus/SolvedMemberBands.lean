import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
/-! # The nodes of the bands of one member at an old answer

The node of one band of a member is paid at an old answer when its demands lie in some old items whose nodes are paid, the labels which
the node reads are among the old items, and the steps it reads are paid: those of the owning symbols at the zero prefix and of the
equations at the zero prefix at budget one, and those of the old transitions of its demands at the budgets of the node. The steps are
paid where the old members ask their transitions.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004,1009–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

/-- The zero labels of the owning symbols of one band. -/
def ownerLabels (j : Fin m) : Finset (Source m q × FlagExponent m) := by
  classical
  exact Finset.univ.image fun y : Fin q × Bool => (Source.symbol j y.1 y.2, 0)

theorem mem_ownerLabels {j : Fin m} {y : Source m q × FlagExponent m} (h : y ∈ ownerLabels j) :
    ∃ (i : Fin q) (im : Bool), y = (Source.symbol j i im, 0) := by
  classical
  obtain ⟨⟨i, im⟩, -, rfl⟩ := Finset.mem_image.mp h
  exact ⟨i, im, rfl⟩

theorem transitionLabels_empty : transitionLabels (∅ : Finset (OldItem m q)) = ∅ := by
  classical
  unfold transitionLabels
  exact Finset.biUnion_empty

theorem eq_of_mem_transitionLabels_singleton {x : OldItem m q} {y : Source m q × FlagExponent m} (h : y ∈ transitionLabels {x}) :
    ∃ B, x = .transition y.1 y.2 B := by
  classical
  unfold transitionLabels at h
  rw [Finset.singleton_biUnion] at h
  cases x with
  | raw s ν => exact absurd h (Finset.notMem_empty _)
  | transition s ν B =>
    obtain rfl := Finset.mem_singleton.mp h
    exact ⟨B, rfl⟩

variable {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

open Classical in
/-- The node of one band is paid when its demands lie in old items whose node is paid, the labels it reads are old items, and the
steps it reads are paid for the given next determinations. -/
theorem bandPaid_of_items {X : SheetService G V mark branch J ρ O A (N + 1)} {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m}
    {K : ℝ} {J' : ComplexSpace q ≃L[ℝ] ComplexSpace q} {sign : Bool} {j : Fin m} {D : Finset (Demand m n k q)} {gain c₀ δ α β₀ : ℝ}
    {tD extra₀ : Finset (OldItem m q)} {β : OldItem m q → ℝ} {extra : OldItem m q → Finset (OldItem m q)}
    {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)} (δ0 : 0 < δ) (α0 : 0 ≤ α)
    (nodes : NodePaid G symbols A₀ clean J' sign j (rawLabels (tD ∪ extra₀ ∪ tD.biUnion extra) ∪ equationKids S symbols A₀ clean sign j)
      ((transitionLabels ∅, β₀) :: tD.toList.map fun x => (transitionLabels {x}, β x)) N δ α c₀ gain D)
    (listed : tD ∪ extra₀ ∪ tD.biUnion extra ⊆ t) (kids : ∀ y ∈ equationKids S symbols A₀ clean sign j, OldItem.raw y.1 y.2 ∈ t)
    (reads : ∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
      (Z = ownerLabels j ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ (Z = transitionLabels ∅ ∧ β' = β₀) ∨
        (∃ x ∈ tD, Z = transitionLabels {x} ∧ β' = β x) →
      StepsRead symbols A₀ clean X.serving.actual X.old nx sign j Z β' d H K (Set.range X.trials.input)) :
    BandPaid symbols A₀ clean X t d H next nexts J' sign j D gain c₀ δ α := by
  classical
  refine ⟨δ0, α0, ownerLabels j, rawLabels (tD ∪ extra₀ ∪ tD.biUnion extra) ∪ equationKids S symbols A₀ clean sign j,
    (transitionLabels ∅, β₀) :: tD.toList.map fun x => (transitionLabels {x}, β x), 1, K, K, K,
    fun l im => Finset.mem_image.mpr ⟨(l, im), Finset.mem_univ _, rfl⟩, reads next (Or.inl rfl) _ _ (Or.inl ⟨rfl, rfl⟩),
    fun y hy => ?_, nodes, fun nx hx => ⟨fun z hz => ?_, reads nx (Or.inr hx) _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact listed (raw_mem_of_mem_rawLabels hy)
    · exact kids y hy
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact reads nx (Or.inr hx) _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hz
      exact reads nx (Or.inr hx) _ _ (Or.inr (Or.inr (Or.inr ⟨x, Finset.mem_toList.mp hx', rfl, rfl⟩)))

namespace SheetService

variable {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- The steps which the node of one band reads at the given next determinations, from the steps of an atlas of a member which an old
answer pays where the old members ask the transitions: those of the owning symbols and of the equations at the zero prefix at budget one,
and those of the old transitions of some old items at given budgets. -/
theorem reads_of_asked {X : SheetService G V mark branch J ρ O A (N + 1)} {C : PacketCore Tag F (n + q) (Fin.append b u)}
    {W : Fin v → PacketRequest m (n + q) k (Fin.append b u)} {x : Fin v} {equation : Fin q → Fin v}
    {symbolAsk : Fin m → Fin q → Bool → List (TransitionRequest m)} {s : Option (Fin m)} {sign : Bool} {j : Fin m} {d : ℕ}
    {H : RateThreshold m} {K β₀ : ℝ} {tD : Finset (OldItem m q)} {β : OldItem m q → ℝ}
    {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)}
    (steps : ∀ next' : X.Index → Bool → Fin m → Tag, (∀ i (h : j.val + 1 < m), next' i sign j = X.old i sign ⟨j.val + 1, h⟩) →
      ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
        (∀ y ∈ Z, Source.At (j.val + 1) y.1 → y.2 ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign y.1 j.val →
          OldStepAsked W x equation symbolAsk s y.1 ⟨sign, j, prefixOf j.castSucc y.2, β'⟩) →
        StepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.old next' sign j Z β' d H K
          (Set.range X.trials.input))
    (follows : ∀ nx, nx = next ∨ nx ∈ nexts → ∀ i (h : j.val + 1 < m), nx i sign j = X.old i sign ⟨j.val + 1, h⟩)
    (owners : ∀ (i : Fin q) (im : Bool), OldStepAsked W x equation symbolAsk s (.symbol j i im) ⟨sign, j, prefixOf j.castSucc 0, 1⟩)
    (eqs : ∀ r, OldStepAsked W x equation symbolAsk s (.equation r) ⟨sign, j, prefixOf j.castSucc 0, 1⟩)
    (items : ∀ o ∈ tD, ∀ (src : Source m q) (ν : FlagExponent m) (B : ℝ), o = .transition src ν B → Source.At (j.val + 1) src →
      ν ∈ readLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) sign src j.val →
      OldStepAsked W x equation symbolAsk s src ⟨sign, j, prefixOf j.castSucc ν, β o⟩) :
    ∀ nx, nx = next ∨ nx ∈ nexts → ∀ (Z : Finset (Source m q × FlagExponent m)) (β' : ℝ),
      (Z = ownerLabels j ∧ β' = 1) ∨ (Z = equationLabels m q ∧ β' = 1) ∨ (Z = transitionLabels ∅ ∧ β' = β₀) ∨
        (∃ o ∈ tD, Z = transitionLabels {o} ∧ β' = β o) →
      StepsRead (contextSymbols S) (memberAtlas C s) (memberClean clean s) X.serving.actual X.old nx sign j Z β' d H K
        (Set.range X.trials.input) := by
  classical
  intro nx hnx Z β' hZ
  refine steps nx (follows nx hnx) Z β' fun y hy atBand read => ?_
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨o, ho, rfl, rfl⟩
  · obtain ⟨i, im, rfl⟩ := mem_ownerLabels hy
    exact owners i im
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
    exact eqs r
  · rw [transitionLabels_empty] at hy
    exact absurd hy (Finset.notMem_empty _)
  · obtain ⟨B, rfl⟩ := eq_of_mem_transitionLabels_singleton hy
    exact items _ ho y.1 y.2 B rfl atBand read

end SheetService

#print axioms bandPaid_of_items
#print axioms SheetService.reads_of_asked

end Hilbert16.CleanRoom.Series
