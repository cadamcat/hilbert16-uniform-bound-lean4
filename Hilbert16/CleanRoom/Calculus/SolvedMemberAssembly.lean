import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedTerminalCover
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSide
/-! # One solved member pays its items

A solved member with its constants fixes its old items before its items. For finitely many items it asks at the old members the
request of its kept items, with all derivatives up to the order of the sheets which serve its nodes, its labels and its backgrounds.
An old answer which contains this request pays, on the trials of one sheet service, the atlases of the member and of its backgrounds and
the steps which the nodes of its bands read; then the member has its estimates at points and its transitions on every family of a new
request which follows the old answer. With its growth and its good and safe columns it replies.
Source: `03-separation.tex:78–205,1107–1115`; `04-calculus.tex:46–158,280–313,407–429,494–537,889–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.ExponentialMonomial (castLeaf)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {A₀ : ListAnswers (V.restrict frameCut) old g}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {V' : ServedChart C'}
  {branch : Space (n + k) → Space q} {near : Set (ComplexSpace n)} {g' : Fin v → PacketRequest m n k b → ℝ}
  {OldSafe : A₀.Answer → ∀ (c : PacketRequest m n k b) {ι : Type}, ControlledPacketTests F b c ι → ι → Set ℝ}
  {e : Fin v}

/-- The requested terminal coefficients of a core are bounded on every family of a request whose ordinary room fits it.
Source: `03-separation.tex:91–98`; `04-calculus.tex:95–109,407–415`. -/
theorem terminalBounded_of_fits {T : Type} {K : PacketCore T F n b} {c Wi : PacketRequest m n k b}
    (fits : OrdinaryRoomFits K (PacketRequest.empty c.ordinary) { c.withItems Wi with ordinaryDomainRequirements := [] }) :
    ∃ M : ℝ, ∀ {ι : Type} {A : ControlledPacketTests F b (c.withItems Wi) ι} (E : ∀ i, PacketEvaluation K (A.test i)),
      TerminalBounded E M := by
  classical
  refine ScaleLoss.exists_terminal_bound K (c.withItems Wi)
    (Wi.labels ∪ (Wi.domainUses.map fun v => (v.sign, v.label)).toFinset) (fun sign α h => ?_) (fun sign ν hν => ?_)
  · rcases h with h | ⟨v, hv, -, hs, hl, -⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, by rw [hs, hl]⟩))
  · refine fits.1 sign (PacketLabel.leaf m ν) rfl ?_
    rcases Finset.mem_union.mp hν with h | h
    · exact Or.inl ⟨h, Finset.notMem_empty _⟩
    · obtain ⟨v, hv, e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨hs, hl⟩ := Prod.mk.inj e
      exact Or.inr (Or.inl ⟨v, hv, List.not_mem_nil, hs, hl⟩)

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)

/-- The request of kept items of the member at one old member, with all derivatives up to a length. -/
def need (Wi : PacketRequest m n k b) (d : ℕ) (x : Fin v) : PacketRequest m (n + q) k (Fin.append b u) :=
  MemberKept.request (M.memberKept J equation ctx symbolSet free band) Wi d (concentricRoom (Fin.append b u) one_pos) x

variable {J} in
theorem keptJ_base {o : OldItem m q} (ho : o ∈ M.keptJ) : o ∈ (M.oldItems J).base := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ho))

variable {J} in
theorem kept_transition (tr : TransitionRequest m) {o : OldItem m q} (ho : o ∈ M.kept tr) : o ∈ (M.oldItems J).transition tr :=
  kept_subset_transition X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e) M.kept_ceil tr
    (Finset.mem_union_left _ ho)

variable {J} in
set_option quotPrecheck false in
local notation "SC" lists:max => listedCore (seriesCore G X.room X.path (old e).core (X.clean e) (X.positive e) (X.inside e) (X.marks e))
  X.tag X.direction lists

end MemberSetting

end Hilbert16.CleanRoom.Series
