import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.CleanRoom.WeightedCurves.SweptListExtension
/-! # A recorded list on its native safe windows

The answers of one served chart can retain the shorter windows of the
sweeps of its members. They still pay the full-window law of the list.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:95–127,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

/-- The selected answers of the finite list have their native short
windows on the same chart as its finite list law. -/
def SweptListedLaw (C : PacketCore Tag F n b) (Y : Fin v → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ),
    FiniteListLaw V near order Y ∧ OneCeilingRooms V near ∧ Nonempty (PacketRegimeWitness C) ∧
    (∃ c₀ : Fin v, (Y c₀).core = C) ∧
    ∃ G : Fin v → PacketRequest m n k b → ℝ,
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧
      ∃ answers : ListAnswers V Y G, answers.ShortWindows

/-- Selected short-window answers give the list law at the original
width of the request. -/
theorem SweptListedLaw.listed (law : SweptListedLaw C Y) : ListedLaw C Y := by
  obtain ⟨V, near, order, finite, one, regime, context, _⟩ := law
  exact ⟨V, near, order, finite, one, regime, context⟩

/-- An own reply already safe at every ready column may share the
short windows of a list without adding a sweep. -/
def OwnPlans.withoutSweeps {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ} (own : OwnPlans V Z g) :
    SweptOwnPlans V Z g where
  toOwnPlanRequests := own.toOwnPlanRequests
  good _ := GoodSweeps.empty V.chart
  good_fits _ := subset_univ _
  good_orders _ := ⟨Nat.zero_le _, Nat.zero_le _⟩
  reply R O J closed planned later fits box _ _ A angular carried rates seed lifts _ _ := by
    obtain ⟨E, D, lift, cutoff, cuts, back, grows, names, sources, cross, columns⟩ :=
      own.reply O J closed ⟨R, planned⟩ later fits box A angular carried rates seed lifts
    exact ⟨E, D, lift, cutoff, cuts, back, grows, names, sources, cross, fun i u start ready _ => columns i u start ready⟩

end Hilbert16.CleanRoom.JointGrowth
