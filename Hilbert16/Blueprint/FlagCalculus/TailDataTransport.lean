import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailDataTransportGoal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Transport of quantitative tails -/

noncomputable section

namespace Hilbert16.Blueprint

private theorem castLiftedEvaluation_lift
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by
  cases h
  rfl

private theorem castLiftedEvaluation_jet
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (h ▸ E).jet word z = E.jet word z := by
  cases h
  rfl

private theorem castLiftedEvaluation_defect
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) (z : ℂ) :
    liftedDefect (h ▸ E) word direction z = liftedDefect E word direction z := by
  cases h
  rfl

private theorem castLiftedRepresentative_tag
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.tag (h ▸ r) = g.tag r := by
  cases h
  rfl

private theorem castLiftedRepresentative_domain
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.domain (h ▸ r) = g.domain r := by
  cases h
  rfl

private theorem castLiftedRepresentative_value
    {Tag : Type} {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') (r : g.Representative) :
    g'.value (h ▸ r) = g.value r := by
  cases h
  rfl

private abbrev transportPrefixTruncation
    {m n : ℕ} {b : Space n} {T T' : PacketTree m n b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (h : T = T') (X : PrefixTruncation T sign j α M) :
    PrefixTruncation T' sign j α M where
  cutoff := X.cutoff
  deeper := X.deeper
  terms := X.terms
  exact_terms := by
    intro a
    simpa only [← h] using X.exact_terms a

/-- Transport the later evaluation along the identification of the two atlases.
Formal detail (no source line, bookkeeping). -/
private def transportLaterTailEvaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (hraw : V.raw = W.raw) (L : LaterTailEvaluation V E) :
    LaterTailEvaluation W E := by
  refine {
    domain := L.domain
    domain_open := L.domain_open
    raw := fun sign α =>
      (congrFun (congrFun hraw sign) α) ▸ L.raw sign α
    lift := ?_
    coverageThreshold := L.coverageThreshold
    coverage_ready := L.coverage_ready
    requested := L.requested
    domain_uses := L.domain_uses
  }
  intro sign j α htail
  have h := congrFun (congrFun hraw sign) ⟨j.castSucc, α⟩
  simpa only [castLiftedEvaluation_lift] using L.lift sign j α htail

private theorem transportLaterTailEvaluation_jet
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)} {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (hraw : V.raw = W.raw) (L : LaterTailEvaluation V E)
    (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((transportLaterTailEvaluation hraw L).raw sign α).jet word z =
      (L.raw sign α).jet word z := by
  dsimp [transportLaterTailEvaluation]
  exact castLiftedEvaluation_jet (congrFun (congrFun hraw sign) α) (L.raw sign α) word z

private theorem transportLaterTailEvaluation_defect
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)} {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (hraw : V.raw = W.raw) (L : LaterTailEvaluation V E)
    (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect ((transportLaterTailEvaluation hraw L).raw sign α) word direction z =
      liftedDefect (L.raw sign α) word direction z := by
  dsimp [transportLaterTailEvaluation]
  exact castLiftedEvaluation_defect (congrFun (congrFun hraw sign) α)
    (L.raw sign α) word direction z

private def transportLaterTailTransition
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, LaterTailEvaluation V (E i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (htree : V.tree = W.tree) (hraw : V.raw = W.raw)
    (X : LaterTailTransition V A E L t H K) :
    LaterTailTransition W A E (fun i => transportLaterTailEvaluation hraw (L i)) t H K := by
  let truncation := transportPrefixTruncation htree X.truncation
  refine {
    truncation := truncation
    remainder := X.remainder
    local_remainder := ?_
    estimate := X.estimate
  }
  intro i z hz
  obtain ⟨U, parent, child, rate, hopen, hzU, hparent, hparentTag,
    hchildren, hlog, hlogTag, hformula⟩ := X.local_remainder i z hz
  let hp := congrFun (congrFun hraw t.sign) ⟨t.band.castSucc, t.prefixValues⟩
  let hc (a : truncation.terms) :=
    congrFun (congrFun hraw t.sign) (PacketLabel.child t.band t.prefixValues a.val)
  refine ⟨U, hp ▸ parent, (fun a => hc a ▸ child a), rate,
    hopen, hzU, ?_, ?_, ?_, hlog, hlogTag, ?_⟩
  · simpa only [castLiftedRepresentative_domain] using hparent
  · simpa only [castLiftedRepresentative_tag] using hparentTag
  · intro a
    constructor
    · simpa only [castLiftedRepresentative_domain] using (hchildren a).1
    · simpa only [castLiftedRepresentative_tag, transportLaterTailEvaluation,
        castLiftedEvaluation_lift] using (hchildren a).2
  · intro word
    simp only [castLiftedRepresentative_value]
    exact hformula word

/-- Carry the summands of the defect along the identification of the later evaluations.
Formal detail (no source line, bookkeeping). -/
private def transportLaterTailSources
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {L : LaterTailEvaluation V E}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (hraw : V.raw = W.raw) (S : LaterTailSources L sign j α word direction H) :
    LaterTailSources (transportLaterTailEvaluation hraw L) sign j α word direction H := by
  refine ⟨S.count, S.source, S.domain, ?_⟩
  intro z hz
  rw [transportLaterTailEvaluation_defect]
  exact S.exact_sum z hz

private theorem transportLaterTailSources_count
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {L : LaterTailEvaluation V E}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (hraw : V.raw = W.raw) (S : LaterTailSources L sign j α word direction H) :
    (transportLaterTailSources hraw S).count = S.count := by
  simp [transportLaterTailSources]

private theorem transportLaterTailSources_source_apply
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {L : LaterTailEvaluation V E}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (hraw : V.raw = W.raw) (S : LaterTailSources L sign j α word direction H)
    (s : Fin (transportLaterTailSources hraw S).count) :
    (transportLaterTailSources hraw S).source s =
      S.source (Fin.cast (transportLaterTailSources_count hraw S) s) := by
  cases S with
  | mk count source domain exact_sum =>
      apply congrArg source
      apply Fin.ext
      simp

/-- Carry the family estimates along the identification of the later evaluations.
Formal detail (no source line, bookkeeping). -/
private def transportUniformLaterTailBounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, LaterTailEvaluation V (E i)}
    (htree : V.tree = W.tree) (hraw : V.raw = W.raw)
    (B : UniformLaterTailBounds V A E L) :
    UniformLaterTailBounds W A E (fun i => transportLaterTailEvaluation hraw (L i)) := by
  refine {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    coverage := B.coverage
    comparisons_diverge := B.comparisons_diverge
    growth := ?_
    side_growth := ?_
    safe_columns := ?_
    transition := ?_
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := ?_
    source_count := ?_
    source_precision := ?_
    source_prefactor := ?_
    source_cost := ?_
  }
  · intro i sign j α htail word hword z hz
    rw [transportLaterTailEvaluation_jet]
    exact B.growth i sign j α htail word hword z hz
  · intro i sign j α htail word hword z hz hdem
    rw [transportLaterTailEvaluation_jet]
    exact B.side_growth i sign j α htail word hword z hz hdem
  · intro i a hstart hready
    obtain ⟨u, hu, hsafe, hgrowth, hcollar⟩ := B.safe_columns i a hstart hready
    refine ⟨u, hu, hsafe, ?_, ?_⟩
    · intro sign j α htail word hword z hz hre
      rw [transportLaterTailEvaluation_jet]
      exact hgrowth sign j α htail word hword z hz hre
    · intro sign j hj α htail hsmall word hword z hz hz' hwin hdem hwindow
      rw [transportLaterTailEvaluation_jet]
      exact hcollar sign j hj α htail hsmall word hword z hz hz' hwin hdem hwindow
  · intro t ht htail
    exact transportLaterTailTransition htree hraw (B.transition t ht htail)
  · intro i sign j α htail hlabel word hword direction
    exact transportLaterTailSources hraw (B.sources i sign j α htail hlabel word hword direction)
  · intro i sign j α htail hlabel word hword direction
    simpa only [transportLaterTailSources_count] using
      B.source_count i sign j α htail hlabel word hword direction
  · intro i sign j α htail hlabel word hword direction s
    have hs := transportLaterTailSources_source_apply hraw
      (B.sources i sign j α htail hlabel word hword direction) s
    rw [hs]
    exact B.source_precision i sign j α htail hlabel word hword direction
      (Fin.cast (transportLaterTailSources_count hraw
        (B.sources i sign j α htail hlabel word hword direction)) s)
  · intro i sign j α htail hlabel word hword direction s
    have hs := transportLaterTailSources_source_apply hraw
      (B.sources i sign j α htail hlabel word hword direction) s
    rw [hs]
    exact B.source_prefactor i sign j α htail hlabel word hword direction
      (Fin.cast (transportLaterTailSources_count hraw
        (B.sources i sign j α htail hlabel word hword direction)) s)
  · intro i sign j α htail hlabel word hword direction s
    have hs := transportLaterTailSources_source_apply hraw
      (B.sources i sign j α htail hlabel word hword direction) s
    rw [hs]
    exact B.source_cost i sign j α htail hlabel word hword direction
      (Fin.cast (transportLaterTailSources_count hraw
        (B.sources i sign j α htail hlabel word hword direction)) s)

/-- Transport the plan and all selected histories along the identification of the atlases.
Formal detail (no source line, bookkeeping). -/
private def transportLaterTailData
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {start : Fin (m + 1)}
    {V W : LaterTailAtlas Tag F n b start}
    {C : PacketCore Tag F n b}
    (htree : V.tree = W.tree) (hraw : V.raw = W.raw)
    (D : LaterTailData C V) : LaterTailData C W := by
  refine {
    plan := D.plan
    plan_held := D.plan_held
    root_requested := D.root_requested
    root_fringe_use := D.root_fringe_use
    truncation := fun R t ht htail =>
      transportPrefixTruncation htree (D.truncation R t ht htail)
    child_use := ?_
    availability := D.availability
    history_tail := fun h u => transportLaterTailEvaluation hraw (D.history_tail h u)
    history_bounds := ?_
  }
  · intro R t ht htail a ha
    exact D.child_use R t ht htail a (by
      simpa only [transportPrefixTruncation] using ha)
  · intro h
    rcases D.history_bounds h with ⟨B⟩
    exact ⟨transportUniformLaterTailBounds htree hraw B⟩

theorem later_tail_data_transport_proof : LaterTailDataTransportStatement := by
  intro Tag m n k F b C start V W htree hraw D
  exact ⟨transportLaterTailData htree hraw D⟩

example : LaterTailDataTransportStatement := later_tail_data_transport_proof

#print axioms later_tail_data_transport_proof

end Hilbert16.Blueprint
