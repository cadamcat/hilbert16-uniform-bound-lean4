import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.PacketCalculus.LiftedEvaluation
/-!
# Common determinations for the initial evaluation of a trial

At a fixed test on one stage, an evaluation of the background and
logarithm atlases serves all of the calculated scalars. Each scalar
has its own cutoffs. Use a cutoff at the selected determination on
the open preimage of its actual representatives.
-/

set_option autoImplicit false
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

private def copy {g h : LiftedFunction Tag d} {input : ℂ → ComplexSpace d} {D : Set ℂ}
    (eq : g = h) (e : LiftedEvaluation g D input) : LiftedEvaluation h D input :=
  ⟨e.lift, e.jet, by subst h; exact e.locally_represented⟩

/-- Transfer the initial flag seed on the same independent trial
inputs. The cutoff evaluation is taken from the target scalar, at
the chosen cutoff lifts. No assertion about unrequested raw labels
is involved. Source: `04-calculus.tex:90–122,223–241,839–855`. -/
def transfer (h : PacketRestriction C K) (e : PacketFlagEvaluation C T)
    (marks : K.Cutoff → Tag) : PacketFlagEvaluation K T where
  lift := e.lift
  root_lifts := by
    have eq : K.firstBand = C.firstBand := Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)
    rw [eq]
    exact e.root_lifts
  background sign j i := copy (congrArg (fun f => f sign j i) h.background.symm)
    (e.background sign j i)
  logarithm sign j i := copy (congrArg (fun f => f sign j i) h.logarithm.symm)
    (e.logarithm sign j i)
  background_lift := e.background_lift
  logarithm_lift := e.logarithm_lift
  background_identity := e.background_identity
  logarithm_identity := e.logarithm_identity
  cutoffDomain c := domain (K.cutoff c) T.input (marks c)
  cutoff c := along (K.cutoff c) T.input (marks c)

theorem transfer_lift (h : PacketRestriction C K) (e : PacketFlagEvaluation C T)
    (marks : K.Cutoff → Tag) : (transfer h e marks).lift = e.lift := rfl

theorem transfer_cutoff (h : PacketRestriction C K) (e : PacketFlagEvaluation C T)
    (marks : K.Cutoff → Tag) (c : K.Cutoff) {z : ℂ} (cont : ContinuousAt T.input z)
    (r : RepresentativeAt (K.cutoff c) (marks c) (T.input z)) :
    z ∈ (transfer h e marks).cutoffDomain c ∧
    ∀ word, ((transfer h e marks).cutoff c).jet word z =
      complexIndependentJet word ((K.cutoff c).value r.representative) (T.input z) :=
  ⟨mem_domain cont r, along_jet _ _ _ cont r⟩

#print axioms transfer
#print axioms transfer_cutoff

end Seed
end Hilbert16.CleanRoom
