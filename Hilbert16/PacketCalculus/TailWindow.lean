import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Tail requests on a retained path -/

namespace Hilbert16.Blueprint

open Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R S : PacketRequest m n k b}

/-- A test contains the tail interval when the requested backward allowance
is no larger than the one already prepared.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
theorem PacketTest.tailRoom_of_backstep (T : PacketTest F n b R)
    (h : S.backstep ≤ R.backstep) : T.TailRoom S where
  ordinary := T.backstep_room.trans (sub_le_sub_left h _)
  path := T.path_backstep.trans (sub_le_sub_left h _)
  angles := T.geometry_backstep.trans_le (sub_le_sub_left h _)

/-- On one retained path the time from the anchor can record any eventual
condition, in particular readiness of a fixed finite collection of operands.
Source: 03-separation.tex:91–112 and 04-calculus.tex:34–42,73–77,356–402. -/
theorem exists_path_threshold_of_eventually (P : FreePath F) {p : ℝ → Prop}
    (h : ∀ᶠ u in atTop, p u) :
    ∃ H : RateThreshold m, (∀ᶠ u in atTop, H.Ready P u) ∧ ∀ u, H.Ready P u → p u := by
  obtain ⟨start, hs⟩ := eventually_atTop.mp h
  refine ⟨⟨[(.sinceAnchor, start - P.anchor)]⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop start] with u hu
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact sub_le_sub_right hu P.anchor
  · intro u hr
    apply hs
    have hc := hr _ (List.mem_singleton_self _)
    change start - P.anchor ≤ u - P.anchor at hc
    exact (sub_le_sub_iff_right _).mp hc

end Hilbert16.Blueprint
