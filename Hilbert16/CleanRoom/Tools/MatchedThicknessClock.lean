import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
/-! # The common clock of the actual lower and ambient sequences

At a matched lower hit, the two immediate sections and both
retentions read the same original ancestor index.
Source: `05-elimination.tex:35–48,383–401,636–659,943–949`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I J D : Endpoint source}

/-- The exact equality needed at the reference has a common eventual
tail. It follows from the actual ancestor clocks of the retests. -/
theorem matched_lift_clock (center : SectionOf X Y) (cut : SectionOf I J)
    (p : Retention X I) (s : ℕ → ℕ) (start : p.Starts s) (C : Segment Y J D) :
    ∀ᶠ a in atTop, s (I.indexAt J cut.2.2.2.1 (J.indexAt D C.earlier a)) =
      X.indexAt Y center.2.2.2.1 (C.index a) := by
  let t := J.indexAt D C.earlier
  let u := I.indexAt J cut.2.2.2.1 ∘ t
  have ht := Endpoint.indexAt_strictMono C.earlier
  have hu := (Endpoint.indexAt_strictMono cut.2.2.2.1).comp ht
  filter_upwards [hu.tendsto_atTop.eventually start.reference_clock,
    ht.tendsto_atTop.eventually C.initial.reference_clock] with a hI hJ
  apply X.history.strict.injective
  calc
    X.index (s (u a)) = I.index (u a) := hI.symm
    _ = J.index (t a) := (congrFun cut.2.2.2.1.index_eq (t a)).symm
    _ = Y.index (C.index a) := hJ
    _ = X.index (X.indexAt Y center.2.2.2.1 (C.index a)) := congrFun center.2.2.2.1.index_eq _

/-- Select the actual tail of the lower member to make its reference
clock agree at every index. -/
theorem matched_lift_clock_on_tail (center : SectionOf X Y) (cut : SectionOf I J)
    (p : Retention X I) (s : ℕ → ℕ) (start : p.Starts s) (C : Segment Y J D) :
    ∃ (t : ℕ → ℕ), StrictMono t ∧ ∀ a,
      s (I.indexAt J cut.2.2.2.1 (J.indexAt D C.earlier (t a))) =
        X.indexAt Y center.2.2.2.1 (C.index (t a)) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp (center.matched_lift_clock cut p s start C)
  let t (a : ℕ) := a+N
  exact ⟨t,fun _ _ lt => Nat.add_lt_add_right lt N,fun a => tail (t a) (Nat.le_add_left N a)⟩

#print axioms matched_lift_clock
#print axioms matched_lift_clock_on_tail

end Hilbert16.CleanRoom.SectionOf
