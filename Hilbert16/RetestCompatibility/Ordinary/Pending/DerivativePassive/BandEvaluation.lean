import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
/-! # Transporting band evaluations while retaining their jets -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {S R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {V W : PacketAtlas Tag F n b}

/-- Keep evaluation domains through a fixed level and discard the others. -/
def bandEvalDomain (d : ℕ) (L : TailEvalOn S V E) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if α.1.val ≤ d then L.domain sign α else ∅

/-- Two atlases agreeing through level `d` have the same band evaluation
jets there. Elsewhere an empty domain permits retaining the old jets and lifts. -/
def bandEvalTransport (d : ℕ) (L : TailEvalOn S V E)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d) : TailEvalOn S W E where
  room := L.room
  coverageThreshold := L.coverageThreshold
  coverage_ready := L.coverage_ready
  domain := bandEvalDomain d L
  domain_open := fun sign α => by
    unfold bandEvalDomain
    split_ifs
    · exact L.domain_open sign α
    · exact isOpen_empty
  raw := fun sign α => {
    lift := (L.raw sign α).lift
    jet := (L.raw sign α).jet
    locally_represented := by
      intro z hz
      by_cases hα : α.1.val ≤ d
      · have hz' : z ∈ L.domain sign α := by
          simpa only [bandEvalDomain, if_pos hα] using hz
        rw [hraw sign α hα]
        simpa only [bandEvalDomain, if_pos hα] using
          (L.raw sign α).locally_represented z hz'
      · simp only [bandEvalDomain, if_neg hα, mem_empty_iff_false] at hz }
  lift := L.lift
  terminal_lift := L.terminal_lift
  requested := fun sign j α hα => by
    simpa only [bandEvalDomain, if_pos (hlabels sign ⟨j.castSucc, α⟩ hα)] using
      L.requested sign j α hα
  domain_uses := fun u hu hb hg => by
    simpa only [bandEvalDomain, if_pos (huses u hu)] using L.domain_uses u hu hb hg

theorem bandEvalTransport_jet (d : ℕ) (L : TailEvalOn S V E)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d)
    (sign : Bool) (α : PacketLabel m) :
    ((bandEvalTransport d L hraw hlabels huses).raw sign α).jet = (L.raw sign α).jet := rfl

theorem bandEvalTransport_lift (d : ℕ) (L : TailEvalOn S V E)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d)
    (sign : Bool) (α : PacketLabel m) :
    ((bandEvalTransport d L hraw hlabels huses).raw sign α).lift = (L.raw sign α).lift := rfl

theorem bandEvalDomain_subset (d : ℕ) (L : TailEvalOn S V E) (sign : Bool)
    (α : PacketLabel m) : bandEvalDomain d L sign α ⊆ L.domain sign α := by
  unfold bandEvalDomain
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

/-- The transport also keeps every loss point inside the old loss domain. -/
theorem bandEvalTransport_lossDomain (d : ℕ) (L : TailEvalOn S V E)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d)
    (sign : Bool) (α : PacketLabel m) :
    (bandEvalTransport d L hraw hlabels huses).lossDomain sign α ⊆ L.lossDomain sign α := by
  unfold TailEvalOn.lossDomain
  split_ifs
  · exact inter_subset_inter subset_rfl (bandEvalDomain_subset d L sign α)
  · exact bandEvalDomain_subset d L sign α

end Hilbert16.RetestCompatibility.DerivativePassive
