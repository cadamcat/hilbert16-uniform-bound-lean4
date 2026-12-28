import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
/-!
# Source lists along the ordinary zero section

A cutoff region of the projected evaluation sees only embedded slots. When
every charged old slot meets one of those embedded slots, the projected
region is the old region. Join regions are the same collars. A source list
for an embedded defect then projects to a source list for the lower defect,
and the uniform bounds keep that list's count, precision, prefactor and
cost lower bound.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

/-- Every nonzero one-slot cutoff jet meets an embedded slot. -/
def EmbeddedCutoffJetsVisible {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (E : PacketEvaluation C U) : Prop :=
  ∀ (c : C.Cutoff) (z : ℂ), z ∈ E.cutoffDomain c →
    (∃ slot : ComplexDerivativeSlot ((n + 1) + k), (E.cutoff c).jet [slot] z ≠ 0) →
    ∃ slot : ComplexDerivativeSlot (n + k),
      (E.cutoff c).jet [embedZeroSectionSlot n k slot] z ≠ 0

/-- Copy a source mechanism onto the pulled-back core. The cutoff index is shared. -/
def projectSourceMechanism {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} {j : Fin m} :
    SourceMechanism C j → SourceMechanism (pullbackCore C) j
  | .cutoff c node earlier dependent child_later cosine later =>
      .cutoff c node earlier dependent child_later cosine later
  | .join node earlier => .join node earlier

theorem projectSourceMechanism_baseline {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    {j : Fin m} (M : SourceMechanism C j) (sign : Bool) (z : ℂ) :
    (projectSourceMechanism M).baseline sign (projectPacketTest U hsec) z =
      M.baseline sign U z := by
  have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
  have hpath : (projectPacketTest U hsec).path = U.path := rfl
  cases M with
  | join i earlier =>
    simp only [SourceMechanism.baseline, projectSourceMechanism, hpath]
  | cutoff c node earlier dependent child_later cosine later =>
    cases cosine <;>
      simp only [SourceMechanism.baseline, projectSourceMechanism, hgeom]

theorem projectSourceMechanism_region {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {j : Fin m} (M : SourceMechanism C j) (sign : Bool) (z : ℂ) :
    z ∈ SourceMechanism.region E sign M ↔
      z ∈ SourceMechanism.region (projectPacketEvaluation U hsec E) sign
        (projectSourceMechanism M) := by
  cases M with
  | join i earlier =>
    simp only [SourceMechanism.region, projectSourceMechanism]
    have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
    simp [hgeom]
  | cutoff c node earlier dependent child_later cosine later =>
    simp only [SourceMechanism.region, projectSourceMechanism]
    constructor
    · rintro ⟨hz, slot, hjet⟩
      obtain ⟨lower, hlower⟩ := hvis c z hz ⟨slot, hjet⟩
      refine ⟨hz, lower, ?_⟩
      have hproj := projectPacketEvaluation_cutoff_jet hsec E c [lower] z
      have hmap : ([lower].map (embedZeroSectionSlot n k)) =
          [embedZeroSectionSlot n k lower] := rfl
      rw [hmap] at hproj
      exact hproj.symm.trans_ne hlower
    · rintro ⟨hz, lower, hjet⟩
      refine ⟨hz, embedZeroSectionSlot n k lower, ?_⟩
      have hproj := projectPacketEvaluation_cutoff_jet hsec E c [lower] z
      have hmap : ([lower].map (embedZeroSectionSlot n k)) =
          [embedZeroSectionSlot n k lower] := rfl
      rw [hmap] at hproj
      exact hproj.trans_ne hjet

theorem pullbackAtom_domain {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (a : PacketAtom C) :
    (pullbackAtom a).domain (projectPacketEvaluation U hsec E) = a.domain E := by
  cases a <;> rfl

/-- The same supported value, read on the projected evaluation. -/
def projectPacketSource {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    PacketSource (projectPacketEvaluation U hsec E) sign j H where
  mechanism := projectSourceMechanism S.mechanism
  value := S.value
  support := by
    intro z hz
    exact (projectSourceMechanism_region hsec E hvis S.mechanism sign z).mp (S.support hz)
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := by
    intro z hz hready hne
    have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
    have hpath : (projectPacketTest U hsec).path = U.path := rfl
    have hz' : z ∈ (U.geometry.room sign j).domain := by
      simpa [hgeom] using hz
    have hready' : H.Ready U.path z.re := by
      simpa [hpath] using hready
    have hbase := projectSourceMechanism_baseline hsec S.mechanism sign z
    have hold := S.cost_comparison z hz' hready' hne
    simpa [hbase] using hold
  cost_positive := by
    intro z hz hready hne
    have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
    have hpath : (projectPacketTest U hsec).path = U.path := rfl
    have hz' : z ∈ (U.geometry.room sign j).domain := by
      simpa [hgeom] using hz
    have hready' : H.Ready U.path z.re := by
      simpa [hpath] using hready
    exact S.cost_positive z hz' hready' hne
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := by
    intro z hz hready
    have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
    have hpath : (projectPacketTest U hsec).path = U.path := rfl
    have hz' : z ∈ (U.geometry.room sign j).domain := by
      simpa [hgeom] using hz
    have hready' : H.Ready U.path z.re := by
      simpa [hpath] using hready
    have hbase := projectSourceMechanism_baseline hsec S.mechanism sign z
    have hold := S.estimate z hz' hready'
    simpa [hbase] using hold

/-- The projected test pays the pulled atom on the same source region: geometry, path, anchor,
backstep, labels and domain uses are unchanged. -/
theorem projectPacketTest_sourceRegion {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (H : RateThreshold m) (sign : Bool) (j : Fin m) (a : PacketAtom C) :
    (projectPacketTest U hsec).sourceRegion H sign j (pullbackAtom a) =
      U.sourceRegion H sign j a := by
  cases a <;> rfl

/-- An embedded defect's source list projects to the lower defect. -/
def projectSourceDecomposition {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} (a : PacketAtom C)
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j a (word.map (embedZeroSectionSlot n k))
      (embedDefectDirection n k direction) H) :
    SourceDecomposition (projectPacketEvaluation U hsec E) sign j (pullbackAtom a)
      word direction H where
  count := D.count
  source q := projectPacketSource hsec E hvis (D.source q)
  atom_domain := by
    rw [projectPacketTest_sourceRegion hsec H sign j a, pullbackAtom_domain hsec E a]
    exact D.atom_domain
  exact_sum := by
    intro z hz
    rw [projectPacketTest_sourceRegion hsec H sign j a] at hz
    exact (pullback_liftedDefect U hsec E a word direction z).trans (D.exact_sum z hz)
  root_count := D.root_count

/-- A lower derivative word of the pulled-back request is an embedded old word. -/
theorem embedWord_mem_of_pullback {m : ℕ}
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives) :
    embedZeroSectionWord n k word ∈ W.derivatives := by
  simpa [pullbackPacketRequest, mem_pullbackDerivativeWords] using hw

/-- A requested atom of the pulled-back request is a requested atom upstairs. -/
theorem requestedSource_of_pullback
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (h : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a)) :
    RequestedSourceObject W sign j a := by
  cases a with
  | raw sign' label =>
    dsimp only [pullbackAtom] at h
    rcases h with ⟨α, ha, hlab⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
    · cases ha
      refine Or.inl ⟨α, rfl, ?_⟩
      exact hlab
    · nomatch ha
    · nomatch ha
  | background sign' band node =>
    dsimp only [pullbackAtom] at h
    rcases h with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
    · nomatch ha
    · cases ha
      exact Or.inr (Or.inl ⟨node, rfl⟩)
    · nomatch ha
  | backgroundRaw node sign' label =>
    dsimp only [pullbackAtom] at h
    rcases h with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, α, ha, hback⟩
    · nomatch ha
    · nomatch ha
    · cases ha
      unfold RequestedBackgroundLabel at hback
      refine Or.inr (Or.inr ⟨node, α, rfl, ?_⟩)
      unfold RequestedBackgroundLabel
      rcases hback with ⟨u, hu, hrest⟩
      refine ⟨u, ?_, hrest⟩
      simpa [pullbackPacketRequest] using hu
  | logarithm _ _ _ =>
    dsimp only [pullbackAtom] at h
    rcases h with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
    all_goals nomatch ha
  | cutoff _ =>
    dsimp only [pullbackAtom] at h
    rcases h with ⟨_, ha, _⟩ | ⟨_, ha⟩ | ⟨_, _, ha, _⟩
    all_goals nomatch ha

/-- The uniform source list of an embedded defect, on the projected evaluation. -/
def projectUniformSources
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k)) :
    SourceDecomposition (projectPacketEvaluation (A.test i) (hsec i) (E i)) sign j
      (pullbackAtom a) word direction B.threshold :=
  projectSourceDecomposition (hsec i) (E i) (hvis i) a
    (word := word) (direction := direction) (H := B.threshold)
    (B.sources i sign j a (requestedSource_of_pullback W a hreq)
      (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
      (embedDefectDirection n k direction))

theorem projectUniformSources_count
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k)) :
    (projectUniformSources A E B hsec hvis i a hreq hw direction).count ≤ B.sourceCount := by
  exact B.source_count i sign j a (requestedSource_of_pullback W a hreq)
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
    (embedDefectDirection n k direction)

theorem projectUniformSources_precision
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (projectUniformSources A E B hsec hvis i a hreq hw direction).count) :
    B.sourcePrecision ≤
      ((projectUniformSources A E B hsec hvis i a hreq hw direction).source q).precision := by
  exact B.source_precision i sign j a (requestedSource_of_pullback W a hreq)
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
    (embedDefectDirection n k direction) q

theorem projectUniformSources_prefactor
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (projectUniformSources A E B hsec hvis i a hreq hw direction).count) :
    ((projectUniformSources A E B hsec hvis i a hreq hw direction).source q).prefactor ≤
      B.constant := by
  exact B.source_prefactor i sign j a (requestedSource_of_pullback W a hreq)
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
    (embedDefectDirection n k direction) q

theorem projectUniformSources_costLower
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (a : PacketAtom C)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (pullbackAtom a))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (projectUniformSources A E B hsec hvis i a hreq hw direction).count) :
    B.sourcePrecision ≤
      ((projectUniformSources A E B hsec hvis i a hreq hw direction).source q).costLower := by
  exact B.source_cost_lower i sign j a (requestedSource_of_pullback W a hreq)
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
    (embedDefectDirection n k direction) q

#print axioms projectPacketTest_sourceRegion
#print axioms embedWord_mem_of_pullback
#print axioms requestedSource_of_pullback
#print axioms projectUniformSources
#print axioms projectUniformSources_count
#print axioms projectUniformSources_precision
#print axioms projectUniformSources_prefactor
#print axioms projectUniformSources_costLower

#print axioms projectSourceMechanism_baseline
#print axioms projectSourceMechanism_region
#print axioms pullbackAtom_domain
#print axioms projectPacketSource
#print axioms projectSourceDecomposition

end Hilbert16.OrdinaryProducers
