import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionGrowthJets
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionSource
import Hilbert16.OrdinaryProducers.SectionTransition
/-!
# Differentiated bounds along the ordinary zero section

A background jet of the projected evaluation is the old background jet of
the embedded word. The differentiated join comparison therefore keeps the
old constant and the old join precision at every requested derivative word.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

/-- The differentiated background join on the projected evaluation is the
old join at the embedded word. The path and the collar are copied. -/
theorem projectDifferentiated_background_join
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (D : DifferentiatedPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (i : ι) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (l : Fin m)
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives) {z : ℂ}
    (hz : z ∈ ((projectPacketTest (A.test i) (hsec i)).geometry.room sign j).collar)
    (hready : D.threshold.Ready (projectPacketTest (A.test i) (hsec i)).path z.re) :
    ‖((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign j l).jet word z -
        ((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign
          ⟨j.val + 1, hj⟩ l).jet word z‖ ≤
      D.constant * Real.exp (-D.joinPrecision *
        (projectPacketTest (A.test i) (hsec i)).path.joinCost j z.re) := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
  have hz' : z ∈ ((A.test i).geometry.room sign j).collar := by
    simpa [hgeom] using hz
  have hready' : D.threshold.Ready (A.test i).path z.re := by
    simpa [hpath] using hready
  have hold := D.differentiated_background_join i sign j hj l
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw) z hz' hready'
  have hjet₁ := projectPacketEvaluation_background_jet (hsec i) (E i) sign j l word z
  have hjet₂ := projectPacketEvaluation_background_jet (hsec i) (E i) sign ⟨j.val + 1, hj⟩ l word z
  rw [hjet₁, hjet₂, hpath]
  exact hold

/-- The normalization formula on the pulled core is the pullback of the old
normalization. Each logarithm atom is unchanged. -/
theorem pullbackFormula_normalization {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (sign : Bool) (j : Fin m) (ν : Space m) :
    pullbackFormula (PacketFormula.normalization (C := C) sign j ν) =
      PacketFormula.normalization (C := pullbackCore C) sign j ν := by
  unfold PacketFormula.normalization
  simp only [pullbackFormula, pullbackFormula_sum, List.map_ofFn]
  refine congrArg PacketFormula.exp (congrArg PacketFormula.sum (congrArg List.ofFn ?_))
  funext i
  simp [pullbackFormula, pullbackAtom]

/-- The background transition on the pulled core is the pullback of the old
background transition. The retained background atom and each zero-child
background-raw atom are unchanged. -/
theorem pullbackFormula_backgroundTransition {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) :
    pullbackFormula (PacketFormula.backgroundTransition (C := C) l sign j terms) =
      PacketFormula.backgroundTransition (C := pullbackCore C) l sign j terms := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [pullbackFormula, pullbackAtom]
  rw [pullbackFormula_sum]
  simp only [List.map_map]
  refine congrArg (PacketFormula.add (PacketFormula.atom (PacketAtom.background sign j l))) ?_
  refine congrArg (fun s => (PacketFormula.constant (-1)).mul s) ?_
  refine congrArg PacketFormula.sum ?_
  induction terms with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, Function.comp_apply, pullbackFormula, pullbackAtom, ih]

/-- A projected source keeps the old value, cost, precision and prefactor.
Its mechanism is the copied mechanism, so the join index is unchanged. -/
theorem projectPacketSource_value
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).value = S.value := rfl

theorem projectPacketSource_cost
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).cost = S.cost := rfl

theorem projectPacketSource_costLower
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).costLower = S.costLower := rfl

theorem projectPacketSource_precision
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).precision = S.precision := rfl

theorem projectPacketSource_prefactor
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).prefactor = S.prefactor := rfl

theorem projectPacketSource_joinIndex
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (hvis : EmbeddedCutoffJetsVisible E)
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) :
    (projectPacketSource hsec E hvis S).mechanism.joinIndex =
      S.mechanism.joinIndex := by
  cases hM : S.mechanism with
  | cutoff c node earlier dependent child_later cosine later =>
    simp [projectPacketSource, projectSourceMechanism, SourceMechanism.joinIndex, hM]
  | join node earlier =>
    simp [projectPacketSource, projectSourceMechanism, SourceMechanism.joinIndex, hM]

/-- Each term of a projected source list is the old term, read on the
projected evaluation. The lists have the same length. -/
theorem projectUniformSources_source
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
    (projectUniformSources A E B hsec hvis i a hreq hw direction).source q =
      projectPacketSource (hsec i) (E i) (hvis i)
        ((B.sources i sign j a (requestedSource_of_pullback W a hreq)
            (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
            (embedDefectDirection n k direction)).source q) := rfl

/-- A raw source of the projected bounds is the projected uniform source list. -/
theorem projectUniformPacketBounds_source_raw
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (σ : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (.raw σ α))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.raw σ α) hreq word hw direction).count) :
    ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.raw σ α) hreq word hw direction).source q =
      projectPacketSource (hsec i) (E i) (hvis i)
        ((B.sources i sign j (.raw σ α)
            (requestedSource_of_pullback W (.raw σ α) hreq)
            (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
            (embedDefectDirection n k direction)).source q) :=
  projectUniformSources_source A E B hsec hvis i (.raw σ α) hreq hw direction q

/-- A background-raw source of the projected bounds is the projected uniform
source list. -/
theorem projectUniformPacketBounds_source_backgroundRaw
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (node : Fin m) (σ : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j
      (.backgroundRaw node σ α))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.backgroundRaw node σ α) hreq word hw direction).count) :
    ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.backgroundRaw node σ α) hreq word hw direction).source q =
      projectPacketSource (hsec i) (E i) (hvis i)
        ((B.sources i sign j (.backgroundRaw node σ α)
            (requestedSource_of_pullback W (.backgroundRaw node σ α) hreq)
            (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
            (embedDefectDirection n k direction)).source q) :=
  projectUniformSources_source A E B hsec hvis i (.backgroundRaw node σ α)
    hreq hw direction q

/-- A background source of the projected bounds is the projected uniform
source list. -/
theorem projectUniformPacketBounds_source_background
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (σ : Bool) (band node : Fin m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j
      (.background σ band node))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.background σ band node) hreq word hw direction).count) :
    ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.background σ band node) hreq word hw direction).source q =
      projectPacketSource (hsec i) (E i) (hvis i)
        ((B.sources i sign j (.background σ band node)
            (requestedSource_of_pullback W (.background σ band node) hreq)
            (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw)
            (embedDefectDirection n k direction)).source q) :=
  projectUniformSources_source A E B hsec hvis i (.background σ band node)
    hreq hw direction q

theorem projectUniformPacketBounds_term_raw
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (σ : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j (.raw σ α))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.raw σ α) hreq word hw direction).count) :
    (⟨i, sign, j, .raw σ α, hreq, word, hw, direction, q⟩ :
        PacketSourceIndex (projectUniformPacketBounds A E B hsec hvis)).term =
      ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.raw σ α) hreq word hw direction).source q := rfl

theorem projectUniformPacketBounds_term_backgroundRaw
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (node : Fin m) (σ : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j
      (.backgroundRaw node σ α))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.backgroundRaw node σ α) hreq word hw direction).count) :
    (⟨i, sign, j, .backgroundRaw node σ α, hreq, word, hw, direction, q⟩ :
        PacketSourceIndex (projectUniformPacketBounds A E B hsec hvis)).term =
      ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.backgroundRaw node σ α) hreq word hw direction).source q := rfl

theorem projectUniformPacketBounds_term_background
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E)
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    (hvis : ∀ i, EmbeddedCutoffJetsVisible (E i))
    (i : ι) {sign : Bool} {j : Fin m} (σ : Bool) (band node : Fin m)
    (hreq : RequestedSourceObject (pullbackPacketRequest W) sign j
      (.background σ band node))
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
      (.background σ band node) hreq word hw direction).count) :
    (⟨i, sign, j, .background σ band node, hreq, word, hw, direction, q⟩ :
        PacketSourceIndex (projectUniformPacketBounds A E B hsec hvis)).term =
      ((projectUniformPacketBounds A E B hsec hvis).sources i sign j
        (.background σ band node) hreq word hw direction).source q := rfl

/-- The projected zero child is the next background band. Both jets are the
old jets of the embedded word, and the admitted fringe is copied. -/
theorem projectBackground_zero_child
    {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundTransition A E l sign j M H K)
    (i : ι) (h : j.val + 1 < m)
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives) {z : ℂ}
    (hz : z ∈ (projectPacketTest (A.test i) (hsec i)).admittedRegion H sign j .fringe) :
    ((projectPacketEvaluation (A.test i) (hsec i) (E i)).backgroundRaw l sign
        (PacketLabel.child j 0 0)).jet word z =
      ((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign
        ⟨j.val + 1, h⟩ l).jet word z := by
  have hjet₁ := projectPacketEvaluation_backgroundRaw_jet (hsec i) (E i) l sign
    (PacketLabel.child j 0 0) word z
  have hjet₂ := projectPacketEvaluation_background_jet (hsec i) (E i) sign ⟨j.val + 1, h⟩ l word z
  rw [hjet₁, hjet₂]
  exact tr.zero_child i h (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw) z hz

#print axioms projectBackground_zero_child
#print axioms pullbackFormula_normalization
#print axioms pullbackFormula_backgroundTransition
#print axioms projectPacketSource_value
#print axioms projectPacketSource_cost
#print axioms projectPacketSource_costLower
#print axioms projectPacketSource_precision
#print axioms projectPacketSource_prefactor
#print axioms projectPacketSource_joinIndex
#print axioms projectUniformSources_source
#print axioms projectUniformPacketBounds_source_raw
#print axioms projectUniformPacketBounds_source_backgroundRaw
#print axioms projectUniformPacketBounds_source_background
#print axioms projectUniformPacketBounds_term_raw
#print axioms projectUniformPacketBounds_term_backgroundRaw
#print axioms projectUniformPacketBounds_term_background

end Hilbert16.OrdinaryProducers
