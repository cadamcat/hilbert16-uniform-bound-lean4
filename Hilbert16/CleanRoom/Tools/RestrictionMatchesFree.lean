import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Comparisons relative to the retained free room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

namespace Retention

/-- Subsequence extraction transfers the comparison to any sequence
whose every subsequence contains an actual regime. -/
theorem MatchesAlongFree.on_sequence {g : Retention E D} (h : g.MatchesAlongFree)
    (x : ℕ → Space (D.n+D.k))
    (lift : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt D.field.core (x ∘ φ ∘ s)) :
    ∀ᶠ a in atTop, g.FreeAdmitted (x a) →
      ∀ᶠ y in 𝓝 (x a), y ∈ D.field.core.realDomain ∧
        g.project y ∈ E.field.core.realDomain ∧ D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,_,W,eq⟩ := lift φ hφ
  refine ⟨s,?_⟩
  have cmp := h W
  rw [eq] at cmp
  exact cmp

/-- A map from a later regime preserving its free inputs admits the
comparison as soon as its ordinary limit is the old base, possibly
after passing to a further subsequence. -/
theorem MatchesAlongFree.pullback_free {g : Retention E D} (h : g.MatchesAlongFree)
    {Tag : Type} {l : ℕ} {c : Space l} {K : PacketCore Tag D.F l c}
    (π : Space (l+D.k) → Space (D.n+D.k))
    (inside : ∀ x ∈ K.realDomain, π x ∈ D.field.core.realDomain)
    (free : ∀ x j, π x (Fin.natAdd D.n j) = x (Fin.natAdd l j))
    (ord : ∀ W : PacketRegimeWitness K, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun a j => π (W.point (s a)) (Fin.castAdd D.k j)) atTop (𝓝 D.b))
    (W : PacketRegimeWitness K) :
    ∀ᶠ a in atTop, g.FreeAdmitted (π (W.point a)) →
      ∀ᶠ y in 𝓝 (π (W.point a)), y ∈ D.field.core.realDomain ∧
        g.project y ∈ E.field.core.realDomain ∧ D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  apply h.on_sequence (π ∘ W.point)
  intro φ hφ
  obtain ⟨s,hs,lim⟩ := ord (reindex W φ hφ)
  obtain ⟨t,ht,regime⟩ := regimeAt_of_free (reindex (reindex W φ hφ) s hs) D.field.core
    (fun a => π (W.point (φ (s a)))) (fun a => inside _ (W.admissible _)) lim (fun a j => free _ j)
  exact ⟨s ∘ t,hs.comp ht,regime⟩

#print axioms MatchesAlongFree.on_sequence
#print axioms MatchesAlongFree.pullback_free

/-- The free-domain condition at the pulled-back reference suffices
for the whole ball comparison there. -/
theorem MatchesAlongFree.pulled_back {g : Retention E D} (h : g.MatchesAlongFree)
    {J : Endpoint source} (tail : D.Earlier J) :
    ∀ᶠ a in atTop, g.FreeAdmitted (D.inputAt J tail (J.anchors.point a)) →
      ∀ᶠ y in 𝓝 (D.inputAt J tail (J.anchors.point a)),
        y ∈ D.field.core.realDomain ∧ g.project y ∈ E.field.core.realDomain ∧
        D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  let x := D.inputAt J tail ∘ J.anchors.point
  have inside (a : ℕ) : x a ∈ D.field.core.realDomain :=
    tail.inside _ (J.anchors.admissible a)
  have tracks := tail.tracks_anchors
  obtain ⟨N,hn⟩ := eventually_atTop.mp (tracks.2.2 1 one_pos)
  apply eventually_of_subseq
  intro φ hφ
  let u := fun a => φ (a+N)
  have hu : StrictMono u := hφ.comp (fun _ _ lt => Nat.add_lt_add_right lt _)
  let A' := reindex D.anchors (D.indexAt J tail ∘ u) ((D.indexAt_strictMono tail).comp hu)
  obtain ⟨s,hs,W,eq⟩ := regimeAt_of_free_near A' D.field.core (x ∘ u)
    (fun a => inside _) (tracks.2.1.comp hu.tendsto_atTop)
    (fun a i => (hn _ ((Nat.le_add_left N a).trans (hφ.id_le _)) i).le)
  refine ⟨fun a => s a + N, ?_⟩
  have compare := h W
  rw [eq] at compare
  exact compare

theorem MatchesAlongFree.pulled_back_ball {g : Retention E D} (h : g.MatchesAlongFree)
    {J : Endpoint source} (tail : D.Earlier J)
    (admission : ∀ᶠ a in atTop, g.FreeAdmitted (D.inputAt J tail (J.anchors.point a))) :
    ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ ball (D.inputAt J tail (J.anchors.point a)) ε,
        y ∈ D.field.core.realDomain ∧ g.project y ∈ E.field.core.realDomain ∧
        D.input y = E.input (g.project y) ∧ g.matchesAt y := by
  filter_upwards [h.pulled_back tail,admission] with a ha adm
  obtain ⟨ε,hε,subset⟩ := Metric.mem_nhds_iff.mp (ha adm)
  exact ⟨ε,hε,subset⟩

#print axioms Primitive.matchesAlongFree
#print axioms MatchesAlongFree.pulled_back_ball

end Retention

end Hilbert16.CleanRoom
