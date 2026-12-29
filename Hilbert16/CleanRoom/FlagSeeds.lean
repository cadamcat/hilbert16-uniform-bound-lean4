import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.CleanRoom.History
/-!
# Common determinations for the initial evaluation of a trial

At a fixed test on one stage, an evaluation of the background and
logarithm atlases serves all of the calculated scalars. Each scalar
has its own cutoffs. Use a cutoff at the selected determination on
the open preimage of its actual representatives.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.PacketCalculus

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R}

namespace Seed

/-- The locally represented part of a path for one specified lift.
Source: `04-calculus.tex:90–109,115–122`. -/
def domain (g : LiftedFunction Tag d) (input : ℂ → ComplexSpace d) (t : Tag) : Set ℂ :=
  {z | ∃ r, g.tag r = t ∧ ∀ᶠ w in 𝓝 z, input w ∈ g.domain r}

theorem mem_domain {g : LiftedFunction Tag d} {input : ℂ → ComplexSpace d} {t : Tag}
    {z : ℂ} (cont : ContinuousAt input z) (r : RepresentativeAt g t (input z)) :
    z ∈ domain g input t :=
  ⟨r.representative, r.same_lift,
    cont.eventually ((g.domain_open _).mem_nhds r.contains)⟩

def along (g : LiftedFunction Tag d) (input : ℂ → ComplexSpace d) (t : Tag) :
    LiftedEvaluation g (domain g input t) input :=
  evaluationOfLocalCoverage g _ input t fun z hz => by
    obtain ⟨r, tag, room⟩ := hz
    obtain ⟨W, sub, op, mem⟩ := mem_nhds_iff.mp room
    exact ⟨W, r, op, mem, tag, fun _ hw => sub hw.1⟩

theorem along_jet (g : LiftedFunction Tag d) (input : ℂ → ComplexSpace d) (t : Tag)
    {z : ℂ} (cont : ContinuousAt input z) (r : RepresentativeAt g t (input z))
    (word : List (ComplexDerivativeSlot d)) :
    (along g input t).jet word z =
      complexIndependentJet word (g.value r.representative) (input z) :=
  evaluation_jet_at_representative (along g input t) (mem_domain cont r) r word

end Seed
end Hilbert16.CleanRoom
