import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # One coherence order for all slots along a finite history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Asking for more common real jets preserves both the raw and
the flag identifications. The same two thresholds still work.
Source: `04-calculus.tex:223–241,663–694,927–939`. -/
def coherenceAt {C : PacketCore T F n b} (law : ComplexDatumLaw C)
    (N : ℕ) (large : law.choose.coherenceOrder ≤ N) : PacketCoherence C N law.choose.plan where
  identifies := by
    intro R R' ι ι' A A' E E' h h'
    obtain ⟨H, H', cover, cover', agree⟩ :=
      law.choose.coherence.identifies R R' ι ι' A A' E E' h h'
    refine ⟨H, H', cover, cover', ?_⟩
    intro i i' z a order order' hz hz' jets
    exact agree i i' z a (large.trans order) (large.trans order') hz hz'
      ⟨jets.1, jets.2.1, fun l hl => jets.2.2 l (hl.trans large)⟩
  identifies_flag := by
    intro R R' ι ι' A A' E E' h h'
    obtain ⟨H, H', cover, cover', agree⟩ :=
      law.choose.coherence.identifies_flag R R' ι ι' A A' E E' h h'
    refine ⟨H, H', cover, cover', ?_⟩
    intro i i' z a order order' hz hz' jets
    exact agree i i' z a (large.trans order) (large.trans order') hz hz'
      ⟨jets.1, jets.2.1, fun l hl => jets.2.2 l (hl.trans large)⟩

namespace Endpoint

def slotOrder (E : Endpoint source) : ℕ :=
  Finset.univ.sup fun i => (E.history.laws i).choose.coherenceOrder

def prefixOrder {l : ℕ} : List (Position source l) → ℕ
  | [] => 0
  | p :: ps => max p.before.slotOrder (prefixOrder ps)

theorem le_prefixOrder {l : ℕ} (p : Position source l) (ps : List (Position source l))
    (h : p ∈ ps) : p.before.slotOrder ≤ prefixOrder ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- This number is chosen before any later request, including a
new derivative order or transition budget. -/
def stackOrder (E : Endpoint source) := max E.slotOrder (prefixOrder E.path)

theorem le_stackOrder {D E : Endpoint source} (h : D.Earlier E) :
    D.slotOrder ≤ E.stackOrder := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · exact le_max_left _ _
  · exact (le_prefixOrder p E.path hp).trans (le_max_right _ _)

/-- A finite stack uses a single order to identify all its
determinations, for all subsequent controlled families.
Source: `04-calculus.tex:223–241,927–939`. -/
theorem stack_coherence (E : Endpoint source) (D : Endpoint source) (h : D.Earlier E)
    (i : Fin (D.d + 1)) :
    Nonempty (PacketCoherence (D.slots i).core E.stackOrder (D.history.laws i).choose.plan) := by
  have hi : (D.history.laws i).choose.coherenceOrder ≤ D.slotOrder :=
    Finset.le_sup (f := fun j => (D.history.laws j).choose.coherenceOrder) (Finset.mem_univ i)
  exact ⟨coherenceAt (D.history.laws i) E.stackOrder (hi.trans (le_stackOrder h))⟩

#print axioms stack_coherence

end Endpoint
end Hilbert16.CleanRoom
