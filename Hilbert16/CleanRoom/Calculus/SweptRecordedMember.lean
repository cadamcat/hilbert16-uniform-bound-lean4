import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.MemberFrame
/-! # A swept list recorded over the frame of a selected member -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- Reindexing the selected answers preserves their short sweep windows. -/
theorem ListAnswers.ShortWindows.comap {S : ListAnswers V Y G} (short : S.ShortWindows)
    {u : ℕ} (index : Fin u → Fin v) :
    (S.comap index).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ part on ι A angular carried seed lifts δ positive := by
    have original : S.On a (range (index ∘ part)) := by
      rw [range_comp]
      exact on
    exact short.reply a (index ∘ part) original ι A angular carried seed lifts δ positive

/-- Take the indicated members of the swept list, allowing repeated
indices and retaining the frame among the selected members.
Source: `03-separation.tex:91–112,149–172` and
`04-calculus.tex:223–241,407–432`. -/
theorem SweptListedLaw.comap (law : SweptListedLaw C Y) {u : ℕ} (index : Fin u → Fin v)
    (frame : ∃ c, (Y (index c)).core = C) :
    SweptListedLaw C (fun i => Y (index i)) := by
  obtain ⟨V, near, order, finite, one, regime, _, G, shape, answers, short⟩ := law
  exact ⟨V, near, order, finite.comap index, one, regime, frame,
    fun i => G (index i), fun i => shape (index i), answers.comap index, short.comap index⟩

/-- The same short sweep windows certify the same evaluations over the
frame of a selected member. -/
theorem ListAnswers.ShortWindows.toMember {S : ListAnswers V Y G} (short : S.ShortWindows)
    (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain) :
    (S.toMember P inside).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι A angular carried seed lifts δ positive := by
    obtain ⟨J, lifts, cutoffs, cuts, back, grows, far, common, ready, columns⟩ :=
      short.reply a index on ι A angular carried seed lifts δ positive
    exact ⟨J.toMember, lifts, cutoffs, cuts, back, grows, far, common, ready, columns⟩

/-- On a common real room the swept law can use the frame of any
selected member and retain the actual answers and short windows.
Source: `03-separation.tex:91–112,149–172` and
`04-calculus.tex:46–77,223–241`. -/
theorem SweptListedLaw.toMember (law : SweptListedLaw C Y) (p : Fin v)
    (members : ∀ i, (Y i).core.realDomain ⊆ (Y p).core.realDomain)
    (regime : PacketRegimeWitness (Y p).core) :
    SweptListedLaw (Y p).core (fun i => (Y i).toMember (Y p)) := by
  obtain ⟨V, near, order, finite, one, _, _, G, shape, answers, short⟩ := law
  have inside := finite.inside p
  exact ⟨V.toMember (Y p) inside, near, order, finite.toMember p inside members, one,
    ⟨regime⟩, ⟨p, rfl⟩, G, shape, answers.toMember (Y p) inside, short.toMember (Y p) inside⟩

/-- When a selected member holds the rooms of the full list, its
singleton keeps the swept answers and the given anchor regime.
Source: `04-calculus.tex:141–158,185–241,1107–1144` and
`05-elimination.tex:233–262`. -/
theorem SweptListedLaw.recordedSingleton (law : SweptListedLaw C Y) (p : Fin v)
    (members : ∀ i, (Y i).core.realDomain ⊆ (Y p).core.realDomain)
    (regime : PacketRegimeWitness (Y p).core) :
    Recorded (Y p).core (fun _ : Fin 1 => (Y p).core) ∧
      ReserveDraft.PreparedRecorded (Y p).core (fun _ : Fin 1 => (Y p).core) := by
  let singleton : Fin 1 → FrameAtom (Y p).core := fun _ => (Y p).toMember (Y p)
  have swept : SweptListedLaw (Y p).core singleton :=
    (law.toMember p members regime).comap (fun _ : Fin 1 => p) ⟨0, rfl⟩
  have listed := swept.listed
  have joint := listed.jointLaw
  exact ⟨⟨1, singleton, id, fun _ => rfl, fun _ => subset_rfl, listed, listed.recutsListed, joint⟩,
    ReserveDraft.PreparedRecorded.of_unreserved
      ⟨1, singleton, id, fun _ => rfl, fun _ => subset_rfl, swept, joint⟩⟩

end Hilbert16.CleanRoom.JointGrowth
