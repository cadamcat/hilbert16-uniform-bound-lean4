import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-!
# The full differentiated packet contract

Finite request plans precede controlled families. Their bounds retain actual
raw representatives, differentiated transitions, source supports, precision
losses and compatible positive background packets. Independent target tests
are supplied along every admissible real anchor sequence.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace SourceMechanism

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {j : Fin m}

def joinIndex : SourceMechanism C j → Option (Fin m)
  | .cutoff _ _ _ _ _ _ _ => none
  | .join i _ => some i

end SourceMechanism

/-- An index into the entire finite source list of one controlled request. -/
structure PacketSourceIndex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) where
  member : ι
  sign : Bool
  band : Fin m
  atom : PacketAtom C
  requested : RequestedSourceObject R sign band atom
  word : List (ComplexDerivativeSlot (n + k))
  word_requested : word ∈ R.derivatives
  direction : DefectDirection (n + k)
  index : Fin (B.sources member sign band atom requested word word_requested direction).count

namespace PacketSourceIndex

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {B : UniformPacketBounds A E}

def term (s : PacketSourceIndex B) : PacketSource (E s.member) s.sign s.band B.threshold :=
  (B.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction).source
    s.index

/-- A source contributes losses at its nonzero points on the usable
part of the band. Source: 03-separation.tex:174–205 and 04-calculus.tex:46–77,407–429. -/
def active (s : PacketSourceIndex B) : Set ℂ :=
  {z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom |
    s.term.value z ≠ 0}

/-- An active point lies in the room of its band.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem mem_room_of_mem_active {s : PacketSourceIndex B} {z : ℂ} (hz : z ∈ s.active) :
    z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
  BandRoom.belowSide_subset_domain _ hz.1.1.1

/-- An active point lies at or below the side of its band.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem mem_belowSide_of_mem_active {s : PacketSourceIndex B} {z : ℂ} (hz : z ∈ s.active) :
    z ∈ ((A.test s.member).geometry.room s.sign s.band).belowSide :=
  hz.1.1.1

/-- An active point is at a time beyond the threshold of its bounds.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem ready_of_mem_active {s : PacketSourceIndex B} {z : ℂ} (hz : z ∈ s.active) :
    B.threshold.Ready (A.test s.member).path z.re :=
  hz.1.1.2.2

/-- An active point is a nonzero point of its source term.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem value_ne_zero_of_mem_active {s : PacketSourceIndex B} {z : ℂ} (hz : z ∈ s.active) :
    s.term.value z ≠ 0 :=
  hz.2

end PacketSourceIndex

/-- Positive background transitions, including the retained zero child.
Source: 04-calculus.tex:141–158. -/
structure UniformBackgroundTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (M : ℝ) (H : RateThreshold m) (K : ℝ) where
  truncation : PrefixTruncation (C.backgroundAtlas l).tree sign j 0 M
  cutoff_positive : 0 < truncation.cutoff
  /-- Every retained child exponent is below `max 0 M + 1`, as in the uniform transitions.
  Source: 03-separation.tex:46–54,132–147 and 04-calculus.tex:291–306. -/
  truncation_terms : ∀ a ∈ truncation.terms, a < max 0 M + 1
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  evaluation : ∀ i, FormulaEvaluation (E i)
    (PacketFormula.backgroundTransition l sign j truncation.terms.toList)
      ((A.test i).admittedRegion H sign j .fringe)
  /-- The differentiated estimate uses that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H sign j .fringe) →
      ‖(evaluation i).jet word z‖ ≤ K * Real.exp
        (-M * (((A.test i).geometry.determination sign j).scale j z).re)
  /-- The retained zero term agrees with the next background on this fringe.
  Source: 04-calculus.tex:46–77,141–158. -/
  zero_child : ∀ i (h : j.val + 1 < m) word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H sign j .fringe) →
      ((E i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word z =
        ((E i).background sign ⟨j.val + 1, h⟩ l).jet word z

/-- Transitions of background-tree labels at nonzero prefixes. The
coefficients of a background transition belong to the next band and are outer
packet expressions with their own transitions.
Source: 03-separation.tex:132–147; 04-calculus.tex:141–158,345–347. -/
structure UniformBackgroundLabelTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) (H : RateThreshold m)
    (K : ℝ) where
  truncation : PrefixTruncation (C.backgroundAtlas l).tree sign j α M
  /-- Every retained child exponent is below `max 0 M + 1`, as in the uniform transitions.
  Source: 03-separation.tex:46–54,132–147 and 04-calculus.tex:291–306. -/
  truncation_terms : ∀ a ∈ truncation.terms, a < max 0 M + 1
  /-- All retained terms use the same ready owning fringe.
  Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:46–77,101–109,141–158. -/
  evaluation : ∀ i, FormulaEvaluation (E i)
    (PacketFormula.backgroundLabelTransition l sign j α truncation.terms.toList)
      ((A.test i).admittedRegion H sign j .fringe)
  /-- The differentiated estimate uses that same interval.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:46–77,101–109. -/
  estimate : ∀ i word, word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).admittedRegion H sign j .fringe) →
      ‖(evaluation i).jet word z‖ ≤ K * Real.exp
        (-M * (((A.test i).geometry.determination sign j).scale j z).re)

/-- In a single band every prefix is empty. -/
theorem Space.eq_zero_of_single_band {j : Fin 1} (α : Space j.val) : α = 0 :=
  funext fun i => absurd i.isLt (by have := j.isLt; omega)

/-- At a point `z` of member `i`, every factor of a band later than `j` that a
product may multiply at a level-`j` join has logarithmic size at most the loss
multiple of the join cost `V_j(z.re)` plus the loss constant: the requested raws
and background raws of the bands `l > j`, the backgrounds of those bands, and
the current scales `Z_{l',l}` (`l ≤ l'`) of their determinations, each on its
band's room. These are the later-rate factors at a level-`j` join; the
current-level normalizations are controlled separately
(`NumericalSourceLossBounds.join_normalization_loss`) and paid by the join
weight. Source: 03-separation.tex:187–204 ("Remaining later-rate,
interpolation, and fixed derivative losses have logarithmic size o(V_i)"),
03-separation.tex:291–294 ("the later real phases are o(V_j) on that collar"),
03-separation.tex:400–410 (`V_j ≫ f_p` for `j < p`; later rates have logarithmic
size `O(f_p)`); 04-calculus.tex:407–452. -/
def JoinFactorsBoundedAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ι) (j : Fin m) (z : ℂ) (V : ℝ) : Prop :=
  (∀ sign (l : Fin m) (α : Space l.val), j < l →
    (A.test i).MainDemandAt R sign ⟨l.castSucc, α⟩ z →
    ∀ word ∈ R.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
    z ∈ (E i).domain sign ⟨l.castSucc, α⟩ →
    logPlusNorm (((E i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤ V) ∧
  (∀ sign (l : Fin m) (α : Space l.val) l', j < l → RequestedBackgroundLabel R sign l α l' →
    ∀ word ∈ R.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
    (A.test i).BackgroundDemandAt R l' sign ⟨l.castSucc, α⟩ z →
    z ∈ (E i).backgroundRawDomain l' sign ⟨l.castSucc, α⟩ →
    logPlusNorm (((E i).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet word z) ≤ V) ∧
  (∀ sign (l : Fin m) l', j < l → ∀ word ∈ R.derivatives,
    z ∈ ((A.test i).geometry.room sign l).domain →
    logPlusNorm (((E i).background sign l l').jet word z) ≤ V) ∧
  (∀ sign (l l' : Fin m), j < l → l ≤ l' → z ∈ ((A.test i).geometry.room sign l).domain →
    |(((A.test i).geometry.determination sign l).scale l' z).re| +
        logPlusNorm (((A.test i).geometry.determination sign l).scale l' z) ≤ V)

/-- The later-band factors at `z` are bounded by the loss multiple of the
level-`j` join cost plus the loss constant (`JoinFactorsBoundedAt`). -/
def JoinFactorsControlledAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (loss : VanishingModulus) (lossConstant : ℝ) (i : ι) (j : Fin m) (z : ℂ) : Prop :=
  JoinFactorsBoundedAt A E i j z (loss.value z.re * (A.test i).path.joinCost j z.re + lossConstant)

/-- A larger bound keeps the later-band factors bounded. -/
theorem JoinFactorsBoundedAt.mono {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {i : ι} {j : Fin m} {z : ℂ} {V V' : ℝ} (h : JoinFactorsBoundedAt A E i j z V)
    (hV : V ≤ V') : JoinFactorsBoundedAt A E i j z V' :=
  ⟨fun sign l α hjl hα word hw hz hd => (h.1 sign l α hjl hα word hw hz hd).trans hV,
    fun sign l α l' hjl hl word hw hz hd hdom =>
      (h.2.1 sign l α l' hjl hl word hw hz hd hdom).trans hV,
    fun sign l l' hjl word hw hz => (h.2.2.1 sign l l' hjl word hw hz).trans hV,
    fun sign l l' hjl hll hz => (h.2.2.2 sign l l' hjl hll hz).trans hV⟩

/-- Band losses concern a factor on the usable part of its own band
where the actual evaluation is defined. A terminal factor has its own domain.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429,455–489. -/
def PacketEvaluation.lossDomain {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if h : α.1.val < m then
    (T.geometry.room sign ⟨α.1.val, h⟩).belowSide ∩ E.domain sign α
  else E.domain sign α

section LossDomain

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A band label's loss domain is the part of its own band at or below the side where its
evaluation is defined. Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem PacketEvaluation.lossDomain_castSucc (E : PacketEvaluation C T) (sign : Bool)
    (j : Fin m) (α : Space j.val) :
    E.lossDomain sign ⟨j.castSucc, α⟩ =
      (T.geometry.room sign j).belowSide ∩ E.domain sign ⟨j.castSucc, α⟩ := by
  simp [PacketEvaluation.lossDomain]

theorem PacketEvaluation.lossDomain_last (E : PacketEvaluation C T) (sign : Bool)
    (α : Space m) : E.lossDomain sign ⟨Fin.last m, α⟩ = E.domain sign ⟨Fin.last m, α⟩ := by
  simp [PacketEvaluation.lossDomain]

/-- The loss domain lies in the evaluation domain.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem PacketEvaluation.lossDomain_subset (E : PacketEvaluation C T) {sign : Bool}
    {α : PacketLabel m} (_hα : (sign, α) ∈ R.labels) :
    E.lossDomain sign α ⊆ E.domain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with h
  · exact Set.inter_subset_right
  · exact subset_rfl

/-- A point lies in the loss domain of a label when it lies at or below the side of the label's
band (band labels) and in the evaluation domain.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem PacketEvaluation.mem_lossDomain {E : PacketEvaluation C T} {sign : Bool} {α : PacketLabel m}
    {z : ℂ} (hband : ∀ h : α.1.val < m, z ∈ (T.geometry.room sign ⟨α.1.val, h⟩).belowSide)
    (hdom : z ∈ E.domain sign α) : z ∈ E.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with h
  · exact ⟨hband h, hdom⟩
  · exact hdom

theorem PacketEvaluation.mem_room_of_mem_lossDomain {E : PacketEvaluation C T} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : α.1.val < m) (hz : z ∈ E.lossDomain sign α) :
    z ∈ (T.geometry.room sign ⟨α.1.val, h⟩).domain := by
  unfold PacketEvaluation.lossDomain at hz
  rw [dif_pos h] at hz
  exact BandRoom.belowSide_subset_domain _ hz.1

theorem PacketEvaluation.mem_domain_of_mem_lossDomain {E : PacketEvaluation C T} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : ¬ α.1.val < m) (hz : z ∈ E.lossDomain sign α) :
    z ∈ E.domain sign α := by
  unfold PacketEvaluation.lossDomain at hz
  rwa [dif_neg h] at hz

/-- Loss domains are monotone in the bands and the evaluation domain: a transport to tests with
smaller bands and an evaluation with a smaller domain has smaller loss domains.
See 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–109,407–429. -/
theorem PacketEvaluation.lossDomain_mono {Tag' : Type} {C' : PacketCore Tag' F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'} (E : PacketEvaluation C T)
    (E' : PacketEvaluation C' T') {sign : Bool} {α : PacketLabel m}
    (hroom : ∀ j : Fin m,
      (T'.geometry.room sign j).belowSide ⊆ (T.geometry.room sign j).belowSide)
    (hdom : E'.domain sign α ⊆ E.domain sign α) : E'.lossDomain sign α ⊆ E.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with h
  · exact Set.inter_subset_inter (hroom _) hdom
  · exact hdom

end LossDomain

section FixedSourceLoss

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Normalizations and numerical join data fixed with the source witness.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,147–158,407–489. -/
structure FixedSourceLossData (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (U : UniformPacketBounds A E) where
  normalization : ∀ i sign r, r ∈ R.normalizations →
    FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
      ((A.test i).geometry.room sign r.band).domain
  joinWeight : ℝ
  joinWeight_nonnegative : 0 ≤ joinWeight
  joinReserve : ℝ
  joinReserve_positive : 0 < joinReserve
  joinReserve_lt_one : joinReserve < 1
  join_precision_room : ∀ (s : PacketSourceIndex U) j,
    s.term.mechanism.joinIndex = some j →
      joinWeight * (A.test s.member).geometry.constant * (A.test s.member).geometry.epsilon j ≤
        joinReserve * (s.term.precision * s.term.costLower)

/-- Source losses at one fixed numerical level and additive constant, on
points ready at the additional threshold. Source: 07-regular.tex:518–529,
570–630; 08-mixed.tex:1185–1206; 06-additive.tex:1453–1517,1579–1586. -/
structure NumericalSourceLossBounds (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (U : UniformPacketBounds A E)
    (D : FixedSourceLossData A E U) (epsilon K : ℝ) (H : RateThreshold m) : Prop where
  cost_large : ∀ (s : PacketSourceIndex U) z, z ∈ s.active →
    H.Ready (A.test s.member).path z.re → 1 ≤ epsilon * s.term.cost z
  /-- At an active cutoff control each requested factor against the cost of that summand.
  See 03-separation.tex:174–205 and 04-calculus.tex:407–452,456–489. -/
  cutoff_raw_loss : ∀ (s : PacketSourceIndex U),
    s.term.mechanism.joinIndex = none → ∀ sign α, ∀ word ∈ R.derivatives,
    ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
    (A.test s.member).MainLossDemandAt R sign α z → z ∈ (E s.member).lossDomain sign α →
      logPlusNorm (((E s.member).raw sign α).jet word z) ≤
        epsilon * s.term.cost z + K
  /-- Only the requested background occurrence enters the cutoff loss.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
  cutoff_background_raw_loss : ∀ (s : PacketSourceIndex U),
    s.term.mechanism.joinIndex = none → ∀ sign (j : Fin m) (α : Space j.val) l,
    RequestedBackgroundLabel R sign j α l → ∀ word ∈ R.derivatives,
    ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
    (A.test s.member).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z →
    z ∈ (E s.member).backgroundRawDomain l sign ⟨j.castSucc, α⟩ →
      logPlusNorm (((E s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) ≤
        epsilon * s.term.cost z + K
  cutoff_background_loss : ∀ (s : PacketSourceIndex U),
    s.term.mechanism.joinIndex = none → ∀ l word, word ∈ R.derivatives →
    ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
      logPlusNorm (((E s.member).background s.sign s.band l).jet word z) ≤
        epsilon * s.term.cost z + K
  cutoff_rule_loss : ∀ (s : PacketSourceIndex U),
    ∀ c r hr hd hl cos hc,
      s.term.mechanism = SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
        logPlusNorm (((E s.member).cutoff c).jet word z) ≤
          epsilon * s.term.cost z + K
  cutoff_normalization_loss : ∀ (s : PacketSourceIndex U),
    s.term.mechanism.joinIndex = none → ∀ r (hr : r ∈ R.normalizations), r.band = s.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
      logPlusNorm ((D.normalization s.member s.sign r hr).jet word z) ≤
        epsilon * s.term.cost z + K
  cutoff_scale_loss : ∀ (s : PacketSourceIndex U),
    s.term.mechanism.joinIndex = none → ∀ sign (j l : Fin m), j ≤ l →
    ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
    z ∈ ((A.test s.member).geometry.room sign j).domain →
      |(((A.test s.member).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((A.test s.member).geometry.determination sign j).scale l z) ≤
        epsilon * s.term.cost z + K
  join_normalization_loss : ∀ (s : PacketSourceIndex U) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), r.band = j →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
      z ∈ ((A.test s.member).geometry.room s.sign j).collar →
      logPlusNorm ((D.normalization s.member s.sign r hr).jet word z) ≤
        D.joinWeight * (((A.test s.member).geometry.determination s.sign j).scale j z).re +
          epsilon * (A.test s.member).path.joinCost j z.re + K
  later_join_normalization_loss : ∀ (s : PacketSourceIndex U) j,
    s.term.mechanism.joinIndex = some j → ∀ r (hr : r ∈ R.normalizations), j < r.band →
    ∀ word ∈ R.derivatives, ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
      z ∈ ((A.test s.member).geometry.room s.sign r.band).domain →
      logPlusNorm ((D.normalization s.member s.sign r hr).jet word z) ≤
        epsilon * (A.test s.member).path.joinCost j z.re + K
  /-- At every active point of a selected join, the later-band factors are
  controlled at the fixed numerical loss level (`JoinFactorsBoundedAt`). Source:
  03-separation.tex:197–202; 04-calculus.tex:425–429. -/
  join_factor_loss : ∀ (s : PacketSourceIndex U) j,
    s.term.mechanism.joinIndex = some j → ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
      JoinFactorsBoundedAt A E s.member j z
        (epsilon * (A.test s.member).path.joinCost j z.re + K)

/-- Numerical loss tails of the same sources and normalizations for every
positive loss level, on the paid points of those sources.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:407–452;
07-regular.tex:559–601; 06-additive.tex:1686–1694. -/
def FixedSourceLossEvent (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (U : UniformPacketBounds A E)
    (D : FixedSourceLossData A E U) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → EventuallyInFamilyThreshold A (fun K H =>
    0 ≤ K ∧ ((∀ e ∈ U.threshold.comparisons, e ∈ H.comparisons) →
      NumericalSourceLossBounds A E U D epsilon K H))

end FixedSourceLoss

/-- Uniform differentiated bounds with numerical loss tails on the same
source witness. The background transitions retain their fixed thresholds
and constants. Source: 04-calculus.tex:59–70,407–429. -/
structure SourceControlledPacketBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    extends UniformPacketBounds A E where
  fixedSourceLossData : FixedSourceLossData A E toUniformPacketBounds
  sourceLossEvent : FixedSourceLossEvent A E toUniformPacketBounds fixedSourceLossData
  /-- The background's zero prefix uses the matching finite transition.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158. -/
  background_transition : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
    UniformBackgroundTransition A E l sign j t.budget threshold constant
  /-- Nonzero prefixes use their own named fringe and budget.
  Source: 04-calculus.tex:101–109,128–158,280–304. -/
  background_label_transition : ∀ l sign (j : Fin m) (α : Space j.val) t, t ∈ R.transitions →
    α ≠ 0 → RequestedBackgroundTransition R l sign j α t →
      UniformBackgroundLabelTransition A E l sign j α t.budget threshold constant
  differentiated_background_join : ∀ i sign (j : Fin m) (h : j.val + 1 < m) l word,
    word ∈ R.derivatives → ∀ z,
    z ∈ ((A.test i).geometry.room sign j).collar → threshold.Ready (A.test i).path z.re →
      ‖((E i).background sign j l).jet word z -
        ((E i).background sign ⟨j.val + 1, h⟩ l).jet word z‖ ≤
      constant * Real.exp (-joinPrecision * (A.test i).path.joinCost j z.re)

/-- Differentiated packet bounds with fixed source data and numerical loss tails.
Source: 04-calculus.tex:59–70,407–429. -/
abbrev DifferentiatedPacketBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) :=
  SourceControlledPacketBounds A E

namespace SourceControlledPacketBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

abbrev normalization (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.normalization

abbrev joinWeight (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.joinWeight

abbrev joinWeight_nonnegative (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.joinWeight_nonnegative

abbrev joinReserve (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.joinReserve

abbrev joinReserve_positive (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.joinReserve_positive

abbrev joinReserve_lt_one (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.joinReserve_lt_one

abbrev join_precision_room (B : SourceControlledPacketBounds A E) :=
  B.fixedSourceLossData.join_precision_room

end SourceControlledPacketBounds

/-! ### Subfamilies of controlled tests and their bounds -/

/-- Select actual old tests without changing their functions, numerical
constants, rate comparisons, background controls or vanishing moduli.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def ControlledPacketTests.reindex {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι κ : Type} (A : ControlledPacketTests F b R ι)
    (index : κ → ι) : ControlledPacketTests F b R κ where
  test := fun i => A.test (index i)
  ordinary_forward_strip := fun i => A.ordinary_forward_strip (index i)
  ordinary_room_width := fun i => A.ordinary_room_width (index i)
  anchorFloor := A.anchorFloor
  anchor_floor := fun i => A.anchor_floor (index i)
  startFloor := A.startFloor
  start_floor := fun i => A.start_floor (index i)
  polylogBound := A.polylogBound
  polylog_bound := fun i => A.polylog_bound (index i)
  bufferBound := A.bufferBound
  buffer_bound := fun i => A.buffer_bound (index i)
  free_rules := fun i => A.free_rules (index i)
  cap_control := A.cap_control.reindex index (fun _ => rfl) (fun _ => le_rfl)
  commonBound := A.commonBound
  commonBound_positive := A.commonBound_positive
  smallJets := A.smallJets
  threshold := A.threshold
  logarithm_comparisons := A.logarithm_comparisons
  speed_comparisons := A.speed_comparisons
  gap_comparisons := A.gap_comparisons
  speed_gap_comparisons := A.speed_gap_comparisons
  comparisons_diverge := fun i => A.comparisons_diverge (index i)
  ordinary_jet_bound := fun i => A.ordinary_jet_bound (index i)
  positive_jet_small := fun L i => A.positive_jet_small L (index i)
  backgroundControl := fun i => A.backgroundControl (index i)
  background_domain := fun i => A.background_domain (index i)
  background_value := fun i => A.background_value (index i)
  background_reference := fun i => A.background_reference (index i)
  background_bound := fun i => A.background_bound (index i)
  geometry_bound := fun i => A.geometry_bound (index i)
  geometry_error := A.geometry_error
  geometry_error_bound := fun i => A.geometry_error_bound (index i)
  individual_return := fun W hW hb i => A.individual_return W hW hb (index i)
  ordinary_room_growth := let ⟨K, hK⟩ := A.ordinary_room_growth; ⟨K, fun i => hK (index i)⟩
  ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict index (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => Set.Subset.rfl) le_rfl
  ordinary_room_drift := let ⟨C, hC⟩ := A.ordinary_room_drift; ⟨C, fun i => hC (index i)⟩

/-- Selecting members of the same family preserves the common bounds and comparison list.
See 04-calculus.tex:46–71. -/
def UniformPacketBounds.reindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (index : κ → ι) :
    UniformPacketBounds (A.reindex index) (fun j => E (index j)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := fun j z hz => B.coverage (index j) z hz
  comparisons_diverge := fun j e he => B.comparisons_diverge (index j) e he
  raw_growth := fun j sign b α word hw z hz =>
    B.raw_growth (index j) sign b α word hw z hz
  side_growth := fun j sign b α word hw z hz hr =>
    B.side_growth (index j) sign b α word hw z hz hr
  background_raw_growth := fun j sign b α l hα word hw z hz hr =>
    B.background_raw_growth (index j) sign b α l hα word hw z hz hr
  background_raw_side := fun j sign b α l hα word hw z hz hr =>
    B.background_raw_side (index j) sign b α l hα word hw z hz hr
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun j sign b l word hw z hz hr => hK (index j) sign b l word hw z hz hr⟩
  safe_columns := fun j a ha hr =>
    B.safe_columns (index j) a ha hr
  transition := fun t ht => {
    truncation := (B.transition t ht).truncation
    truncation_terms := (B.transition t ht).truncation_terms
    evaluation := fun j => (B.transition t ht).evaluation (index j)
    estimate := fun j word hw z hz => (B.transition t ht).estimate (index j) word hw z hz
  }
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := fun j sign b h l z hz hr =>
    B.background_join (index j) sign b h l z hz hr
  background_fringe := fun j sign b h l z hz hr =>
    B.background_fringe (index j) sign b h l z hz hr
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun j sign b a ha word hw dir =>
    B.sources (index j) sign b a ha word hw dir
  source_count := fun j sign b a ha word hw dir =>
    B.source_count (index j) sign b a ha word hw dir
  source_precision := fun j sign b a ha word hw dir q =>
    B.source_precision (index j) sign b a ha word hw dir q
  source_prefactor := fun j sign b a ha word hw dir q =>
    B.source_prefactor (index j) sign b a ha word hw dir q
  source_cost_lower := fun j sign b a ha word hw dir q =>
    B.source_cost_lower (index j) sign b a ha word hw dir q

def PacketSourceIndex.unindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E} (index : κ → ι)
    (s : PacketSourceIndex (B.reindex index)) : PacketSourceIndex B where
  member := index s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- A plan fixes the finite comparison expressions before family constants
and their numerical far thresholds are chosen. The planned comparisons do not
use the anchor clock: a packet chooses them before any family and its anchors,
so they are expressions in the path's own rates (the clock serves only the
thresholds of later families).
Source: 03-separation.tex:91–112,1380–1392; 02-flags.tex:288–291. -/
structure QuantitativePacketPlan {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b)
    extends PacketPlan R where
  comparisons : List (RateExpression m)
  comparisons_clockFree : ∀ e ∈ comparisons, e.ClockFree

/-- Exact truncations and their finite child uses are chosen before a test
family. The selected terms determine the coefficient neighborhoods needed for
the request.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:141–158,291–304. -/
structure PlannedPacketRequest {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    extends QuantitativePacketPlan R where
  buffer_requests : ∀ p ∈ R.angularBufferPowers, p ∈ working.angularBufferPowers
  safe_interval : working.safeIntervalLength ≤ R.safeIntervalLength
  collar_window : R.collarWindowConstant ≤ working.collarWindowConstant
  truncation : ∀ t ∈ working.transitions,
    PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget
  /-- Retained child exponents are below `max 0 budget + 1`, as in the uniform transitions.
  Source: 03-separation.tex:46–54,132–147 and 04-calculus.tex:291–306. -/
  truncation_terms : ∀ t ht, ∀ a ∈ (truncation t ht).terms, a < max 0 t.budget + 1
  child_use : ∀ t ht a, a ∈ (truncation t ht).terms →
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
        working.domainUses
  /-- The zero background truncation is chosen only at its matching
  sign, band and prefix. Source: 04-calculus.tex:141–158,280–304. -/
  backgroundTruncation : ∀ l sign j t, t ∈ working.transitions → t.Matches sign j 0 →
    PrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget
  /-- The same ceiling for the zero background truncations.
  Source: 03-separation.tex:46–54,132–147 and 04-calculus.tex:291–306. -/
  backgroundTruncation_terms : ∀ l sign j t ht matchAt,
    ∀ a ∈ (backgroundTruncation l sign j t ht matchAt).terms, a < max 0 t.budget + 1
  /-- Each child is used on the fringe of the named transition.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158. -/
  background_child_use : ∀ l sign j t ht matchAt a,
    a ∈ (backgroundTruncation l sign j t ht matchAt).terms →
    ({sign := sign, label := PacketLabel.child j 0 a,
      backgroundNode := some l, owner := j, region := .fringe} : PacketDomainUse m) ∈
        working.domainUses

def ControlledPacketTests.Covers {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (expressions : List (RateExpression m)) : Prop :=
  ∀ e ∈ expressions, ∃ t ∈ A.threshold.comparisons, e = t.1

/-- An arbitrary real anchor sequence in the regime, with its actual current
logarithms and retained ordinary inputs. No chosen path parametrization is
part of the target data. Source: 03-separation.tex:78–112. -/
structure PacketTargets {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (R : PacketRequest m n k b) where
  firstBand : Fin m
  firstBand_zero : firstBand.val = 0
  point : ℕ → Space (n + k)
  point_admissible : ∀ q, point q ∈ C.realDomain
  lift : ℕ → Tag
  lift_real : ∀ q, lift q = C.realLift (point q)
  central : ∀ q, RepresentativeAt C.central (lift q) (fun j => (point q j : ℂ))
  logarithm : ∀ q i, RepresentativeAt (C.logarithm true firstBand i) (lift q)
    (fun j => (point q j : ℂ))
  background : ∀ q i, RepresentativeAt (C.background true firstBand i) (lift q)
    (fun j => (point q j : ℂ))
  logarithm_real : ∀ q i, (logarithm q i).value.im = 0
  background_real : ∀ q i, (background q i).value.im = 0
  ordinary_range : ∀ q, (fun j => (point q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller
  flag : FlagSequence F
  flag_saturated : Saturated flag
  flag_scale : ∀ q i, flag.scale q i = Real.exp (logarithm q i).value.re
  flag_background : ∀ q i, flag.background q i = (background q i).value.re

/-- Controlled independent tests through the selected anchors. Numerical
thresholds can be increased because their expressions diverge on anchors,
not merely at infinity on each separate path. The family's threshold does not
use the anchor clock (the anchor families are the packet's own choice; the clock
serves only the thresholds of later families).
Source: 02-flags.tex:288–350; 04-calculus.tex:704–794; 03-separation.tex:1380–1392. -/
structure IndependentAnchorTests {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (targets : PacketTargets C R) (expressions : List (RateExpression m)) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  family : ControlledPacketTests F b R ℕ
  evaluation : ∀ q, PacketEvaluation C (family.test q)
  comparisons : family.Covers expressions
  /-- One finite threshold covers the anchor family before the anchor
  index is chosen. Its expressions diverge at the selected anchors.
  Source: 03-separation.tex:1335–1354,1380–1392 and 04-calculus.tex:46–77. -/
  coverage : ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ family.threshold.comparisons, e.1 = t.1) ∧
    ∀ q (z : ℂ), (family.test q).InWindow H z.re →
      (family.test q).CoverAt (evaluation q).domain (evaluation q).backgroundRawDomain z
  anchor_input : ∀ q, (family.test q).input (family.test q).workingAnchor =
    fun j => (targets.point (subsequence q) j : ℂ)
  anchor_room : ∀ q sign,
    ((family.test q).workingAnchor : ℂ) ∈
      ((family.test q).geometry.room sign targets.firstBand).domain
  anchor_lift : ∀ q sign,
    (evaluation q).lift sign targets.firstBand = targets.lift (subsequence q)
  anchors_far : ∀ e ∈ family.threshold.comparisons,
    Tendsto (fun q => e.1.eval (family.test q).path (family.test q).workingAnchor) atTop atTop
  threshold_clockFree : ∀ e ∈ family.threshold.comparisons, e.1.ClockFree

/-- Two finite requests evaluate the same independent path inputs. -/
def PacketTest.SameInputs {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R') : Prop :=
  T.path.freeLog = U.path.freeLog ∧ T.path.referenceLog = U.path.referenceLog ∧
    T.path.referenceBackground = U.path.referenceBackground ∧
    T.path.uncappedAnchor = U.path.uncappedAnchor ∧ T.path.anchor = U.path.anchor ∧
    T.ordinary.value = U.ordinary.value

/-- At each previously selected join, every transition in the
continuation already occurs in the original request with the same
sign, prefix and budget. Refinement supplies the reverse inclusion.
Source: `03-separation.tex:132–147,191–204,1107–1115,1211–1254`,
`04-calculus.tex:504–534`. -/
def PacketRequest.KeepsJoinedTransitions {m n k : ℕ} {b : Space n}
    (R R' : PacketRequest m n k b) : Prop :=
  ∀ t ∈ R'.transitions, t.band ∈ R.retainedJoins → t ∈ R.transitions

/-- On a selected path keep the earlier joins, their angles and the
transition data already fixed there. Further normalizations at those
joins use only later rates. New transition budgets can be requested
at subsequent levels as the path proceeds.
Source: `03-separation.tex:91–112,132–147,191–204,1107–1115,1211–1254`,
`04-calculus.tex:34–42,494–537`. -/
def LaterRequestExtension {m n k : ℕ} {b : Space n}
    (R R' : PacketRequest m n k b) : Prop :=
  R.Refines R' ∧ (∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ R'.maximumJoinEpsilon j) ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ R'.angularBufferPowers) ∧
    R'.safeIntervalLength ≤ R.safeIntervalLength ∧ R.collarWindowConstant ≤ R'.collarWindowConstant ∧
    (∀ r ∈ R'.normalizations, r ∉ R.normalizations →
    ∀ j ∈ R.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0) ∧
    R.KeepsJoinedTransitions R'

/-- The selected transition list is unchanged at a retained join,
up to order and repetitions. Source: `03-separation.tex:132–147,1107–1115`. -/
theorem LaterRequestExtension.joined_iff {m n k : ℕ} {b : Space n}
    {R R' : PacketRequest m n k b} (h : LaterRequestExtension R R')
    {t : TransitionRequest m} (held : t.band ∈ R.retainedJoins) :
    t ∈ R'.transitions ↔ t ∈ R.transitions :=
  ⟨fun ht => h.2.2.2.2.2.2 t ht held, h.1.2.2.2.2.2.2.1 t⟩

/-- A finite request chooses the needed child domains and truncations.
The seed gives only the retained determinations of each member (lifts,
backgrounds, logarithms, background-atlas raws, cutoffs); a response evaluates
the packet's raw labels along the narrowed members at those lifts and supplies
unrequested children after narrowing.
Its numerical thresholds must retain sufficiently far real anchors.
Source: 03-separation.tex:78–105; 04-calculus.tex:93–96,108–122. -/
structure FlagPacketResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  family : ControlledPacketTests F b R ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  bounds : DifferentiatedPacketBounds family evaluation
  same_inputs : ∀ i, (A.test i).SameInputs (family.test i)
  domain_subset : ∀ i sign j,
    ((family.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  side_weight : ∀ i, (family.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  side_power : ∀ i, (family.test i).geometry.sidePower = (A.test i).geometry.sidePower
  /-- At the joins the request retains the response keeps the seed's angle; at the other joins it may select a
  smaller angle, a more vertical join chosen for its family once the family's precision is known.
  Source: 03-separation.tex:132–147,1211–1218; 04-calculus.tex:528–537. -/
  epsilon : ∀ i j, (family.test i).geometry.epsilon j ≤ (A.test i).geometry.epsilon j ∧
    (j ∈ R.retainedJoins → (family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j)
  /-- The sides are the seed's. At the retained joins the good contours are the seed's; at the other joins the
  response's good contour lies at or above the seed's.
  Source: 03-separation.tex:132–147,1211–1218; 04-calculus.tex:528–537. -/
  contours : ∀ i sign j u, ((family.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).start < u →
      (((A.test i).geometry.room sign j).good u ≤ ((family.test i).geometry.room sign j).good u ∧
        (j ∈ R.retainedJoins →
          ((family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u)) ∧
      ((family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u
  side_defining : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    (family.test i).geometry.sideDefining sign j z = (A.test i).geometry.sideDefining sign j z
  cutoff_overlap : ∀ i c word z,
    z ∈ (evaluation i).cutoffDomain c → z ∈ (seed i).cutoffDomain c →
      ((evaluation i).cutoff c).jet word z = ((seed i).cutoff c).jet word z
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- Coverage on the retained angles uses the original member's time
  window, even if the response changes its working anchor.
  Source: 03-separation.tex:91–112,1335–1354 and 04-calculus.tex:46–77. -/
  seed_coverage : ∀ i (z : ℂ), (A.test i).InWindow threshold z.re →
    (family.test i).CoverAt (evaluation i).domain (evaluation i).backgroundRawDomain z
  retained_threshold_expressions : ∀ e ∈ A.threshold.comparisons,
    ∃ t ∈ family.threshold.comparisons, e.1 = t.1
  family_threshold_expressions : ∀ e ∈ family.threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- Wherever the narrowed family's threshold is met, the seed family's threshold is met:
  domains are narrowed and starts taken sufficiently far, never earlier.
  Source: 03-separation.tex:93–95; 04-calculus.tex:46–62. -/
  family_ready : ∀ i u, family.threshold.Ready (family.test i).path u →
    A.threshold.Ready (A.test i).path u
  /-- On the narrowed rooms each band keeps the seed's retained logarithm.
  Source: 03-separation.tex:78–109; 04-calculus.tex:93–96,108–122. -/
  family_logarithm : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
    ((family.test i).geometry.determination sign j).logarithm j z =
      ((A.test i).geometry.determination sign j).logarithm j z
  full_forward_ray : ∀ i u,
    (A.test i).workingAnchor - R.backstep < u → threshold.Ready (A.test i).path u →
      ∀ sign, (u : ℂ) ∈ ((family.test i).geometry.room sign C.firstBand).domain
  lifts : ∀ i sign j, (evaluation i).lift sign j = (seed i).lift sign j

section ResponseJoins

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Angles equal to the seed's at every join are angles of a response. -/
theorem responseAngles_of_eq {family : ControlledPacketTests F b R ι}
    (h : ∀ i j, (family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j) :
    ∀ i j, (family.test i).geometry.epsilon j ≤ (A.test i).geometry.epsilon j ∧
      (j ∈ R.retainedJoins → (family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j) :=
  fun i j => ⟨(h i j).le, fun _ => h i j⟩

/-- Contours equal to the seed's at every join are contours of a response. -/
theorem responseContours_of_eq {family : ControlledPacketTests F b R ι}
    (h : ∀ i sign j u, ((family.test i).geometry.room sign j).start < u →
      ((A.test i).geometry.room sign j).start < u →
        ((family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
        ((family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u) :
    ∀ i sign j u, ((family.test i).geometry.room sign j).start < u →
      ((A.test i).geometry.room sign j).start < u →
        (((A.test i).geometry.room sign j).good u ≤ ((family.test i).geometry.room sign j).good u ∧
          (j ∈ R.retainedJoins →
            ((family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u)) ∧
        ((family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u :=
  fun i sign j u hf hA =>
    ⟨⟨(h i sign j u hf hA).1.ge, fun _ => (h i sign j u hf hA).1⟩, (h i sign j u hf hA).2⟩

variable {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The response's angle is at most the seed's. -/
theorem FlagPacketResponse.epsilon_le (O : FlagPacketResponse A seed) (i : ι) (j : Fin m) :
    (O.family.test i).geometry.epsilon j ≤ (A.test i).geometry.epsilon j :=
  (O.epsilon i j).1

/-- At a retained join the response's angle is the seed's. -/
theorem FlagPacketResponse.epsilon_retained (O : FlagPacketResponse A seed) (i : ι) {j : Fin m}
    (hj : j ∈ R.retainedJoins) : (O.family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j :=
  (O.epsilon i j).2 hj

/-- The response's sides are the seed's. -/
theorem FlagPacketResponse.side_eq (O : FlagPacketResponse A seed) (i : ι) (sign : Bool) (j : Fin m) (u : ℝ)
    (hf : ((O.family.test i).geometry.room sign j).start < u) (hA : ((A.test i).geometry.room sign j).start < u) :
    ((O.family.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u :=
  (O.contours i sign j u hf hA).2

/-- The response's good contour lies at or above the seed's. -/
theorem FlagPacketResponse.good_le (O : FlagPacketResponse A seed) (i : ι) (sign : Bool) (j : Fin m) (u : ℝ)
    (hf : ((O.family.test i).geometry.room sign j).start < u) (hA : ((A.test i).geometry.room sign j).start < u) :
    ((A.test i).geometry.room sign j).good u ≤ ((O.family.test i).geometry.room sign j).good u :=
  (O.contours i sign j u hf hA).1.1

/-- At a retained join the response's good contour is the seed's. -/
theorem FlagPacketResponse.good_retained (O : FlagPacketResponse A seed) (i : ι) (sign : Bool) {j : Fin m}
    (hj : j ∈ R.retainedJoins) (u : ℝ) (hf : ((O.family.test i).geometry.room sign j).start < u)
    (hA : ((A.test i).geometry.room sign j).start < u) :
    ((O.family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u :=
  (O.contours i sign j u hf hA).1.2 hj

/-- The response keeps the seed's angle and good contour at every join: it selects no join of its own.
Source: 03-separation.tex:132–147,1211–1218; 04-calculus.tex:90–93,528–537. -/
def FlagPacketResponse.KeepsJoins (O : FlagPacketResponse A seed) : Prop :=
  (∀ i j, (O.family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j) ∧
  ∀ i sign j u, ((O.family.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).start < u →
      ((O.family.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u

/-- A response to a request retaining every join keeps every join. -/
theorem FlagPacketResponse.keepsJoins_of_retained (O : FlagPacketResponse A seed)
    (h : ∀ j, j ∈ R.retainedJoins) : O.KeepsJoins :=
  ⟨fun i j => O.epsilon_retained i (h j), fun i sign j u hf hA => O.good_retained i sign (h j) u hf hA⟩

/-- A response on the seed family itself keeps every join. -/
theorem FlagPacketResponse.keepsJoins_of_family_eq (O : FlagPacketResponse A seed) (h : O.family = A) :
    O.KeepsJoins :=
  ⟨fun i j => by rw [h], fun i sign j u _ _ => by rw [h]⟩

end ResponseJoins

/-- A response to a family with full seed evaluations reads only their
retained determinations. -/
abbrev PacketResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (seed : ∀ i, PacketEvaluation C (A.test i)) :=
  FlagPacketResponse A (fun i => (seed i).flag)

/-- A compatible enlargement retains the old inner functions, lifts and joins.
Its start and collar width may shrink separately for each family member.
Source: 03-separation.tex:106–109,146–147,201–204. -/
structure CompatiblePacketEnlargement {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R R' : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (A' : ControlledPacketTests F b R' ι) (E' : ∀ i, PacketEvaluation C (A'.test i)) where
  response : PacketResponse A' E'
  raw_lifts : ∀ i sign α, (sign, α) ∈ R.labels →
    ((response.evaluation i).raw sign α).lift = ((E i).raw sign α).lift
  joins : ∀ i sign j, j ∈ R.retainedJoins →
    (response.family.test i).geometry.epsilon j = (A.test i).geometry.epsilon j ∧
      ∀ u, ((response.family.test i).geometry.room sign j).start < u →
        ((A.test i).geometry.room sign j).start < u →
          ((response.family.test i).geometry.room sign j).good u =
            ((A.test i).geometry.room sign j).good u
  collars : ∀ i sign j, j ∈ R.retainedJoins →
    ((response.family.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar

/-- A genuine saturated real anchor sequence. This excludes an empty real
regime, even before a finite request shrinks its ordinary room. -/
structure PacketRegimeWitness {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) where
  point : ℕ → Space (n + k)
  admissible : ∀ q, point q ∈ C.realDomain
  ordinary_converges : Tendsto (fun q => fun j : Fin n => point q (Fin.castAdd k j))
    atTop (𝓝 b)
  flag : FlagSequence F
  flag_saturated : Saturated flag
  flag_scale : ∀ q i,
    flag.scale q i = Real.exp (C.realLogarithm (point q) (admissible q) i).value.re
  flag_background : ∀ q i,
    flag.background q i = (C.realBackground (point q) (admissible q) i).value.re

/-- An evaluation of the flag atoms along a test: the retained determinations
(lifts, band backgrounds and logarithms, cutoffs) and the raws of the
background packets at those lifts, with the ties of a packet evaluation among
them. It is the part of a packet evaluation that does not depend on which
labels of the packet's own raw atlas, or which domain uses, a request asks for.
Source: 03-separation.tex:78–86,106–109,132–147; 04-calculus.tex:93–96,141–158,337–354. -/
structure PacketFlagAtomEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) extends PacketFlagEvaluation C T where
  backgroundRawDomain : Fin m → Bool → PacketLabel m → Set ℂ
  backgroundRawDomain_open : ∀ l sign α, IsOpen (backgroundRawDomain l sign α)
  backgroundRaw : ∀ l sign α, LiftedEvaluation ((C.backgroundAtlas l).raw sign α)
    (backgroundRawDomain l sign α) T.input
  backgroundRaw_lift : ∀ l sign (j : Fin m) (α : Space j.val),
    (backgroundRaw l sign ⟨j.castSucc, α⟩).lift = lift sign j
  terminalLift : Bool → Tag
  backgroundRaw_terminal_lift : ∀ l sign (ν : Space m),
    (backgroundRaw l sign (PacketLabel.leaf m ν)).lift = terminalLift sign
  background_zero_prefix : ∀ l sign (j : Fin m),
    (T.geometry.room sign j).domain ⊆ backgroundRawDomain l sign ⟨j.castSucc, 0⟩
  background_zero_value : ∀ l sign (j : Fin m) word z,
    z ∈ (T.geometry.room sign j).domain →
      (backgroundRaw l sign ⟨j.castSucc, 0⟩).jet word z = (background sign j l).jet word z

/-- The flag atoms of a packet evaluation. -/
def PacketEvaluation.flagAtoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) : PacketFlagAtomEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value

/-- The flag atoms: every atom except the labels of the packet's own raw
atlas. They are read from the retained determinations of a test and from the
background packets.
Source: 04-calculus.tex:93–96,141–158,337–354. -/
inductive PacketFlagAtom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) where
  | backgroundRaw (node : Fin m) (sign : Bool) (label : PacketLabel m)
  | background (sign : Bool) (band node : Fin m)
  | logarithm (sign : Bool) (band node : Fin m)
  | cutoff (c : C.Cutoff)

namespace PacketFlagAtom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A flag atom as a packet atom. -/
def toAtom : PacketFlagAtom C → PacketAtom C
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

def function (a : PacketFlagAtom C) : LiftedFunction Tag (n + k) :=
  a.toAtom.function

def domain {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation C T) : PacketFlagAtom C → Set ℂ
  | .backgroundRaw l sign α => E.backgroundRawDomain l sign α
  | .background sign j _ => (T.geometry.room sign j).domain
  | .logarithm sign j _ => (T.geometry.room sign j).domain
  | .cutoff c => E.cutoffDomain c

def evaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation C T) (a : PacketFlagAtom C) :
    LiftedEvaluation a.function (a.domain E) T.input :=
  match a with
  | .backgroundRaw l sign α => E.backgroundRaw l sign α
  | .background sign j l => E.background sign j l
  | .logarithm sign j l => E.logarithm sign j l
  | .cutoff c => E.cutoff c

theorem evaluation_flagAtoms_lift {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketFlagAtom C) :
    (a.evaluation E.flagAtoms).lift = (a.toAtom.evaluation E).lift := by
  cases a <;> rfl

theorem domain_flagAtoms {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketFlagAtom C) :
    a.domain E.flagAtoms = a.toAtom.domain E := by
  cases a <;> rfl

end PacketFlagAtom

/-- Coherence of the flag atoms (background raws, band backgrounds and
logarithms, cutoffs) read through their evaluations alone. Coherence is a
property of the tests: their identity does not depend on which labels of the
packet's own raw atlas a request evaluates along them. Same thresholds, order,
jet equivalence, readiness and conclusion as `PacketCoherence.identifies`.
Source: 04-calculus.tex:223–231,662–673,927–939. -/
def PacketFlagCoherence {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
    (A : ControlledPacketTests F b (plan R).working ι)
    (A' : ControlledPacketTests F b (plan R').working ι')
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i))
    (E' : ∀ i, PacketFlagAtomEvaluation C (A'.test i)),
    A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketFlagAtom C),
      order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) =
        C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
          a.function.value r'.representative

/-- A fixed finite chart stack has one coherence order for its intrinsic
raw germs. Only primitive lifts are matched; solved-sheet choices may differ
before coherence identifies their local germs. Future labels, derivative
orders and transition budgets do not change this order. The common real
input jets are taken at a real point of both tests' ordinary domains, where
the real inputs are analytic. At the same order the flag atoms are identified
through their own evaluations (`identifies_flag`).
Source: 04-calculus.tex:223–241,663–694,927–939. -/
structure PacketCoherence {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) where
  identifies : ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
    (A : ControlledPacketTests F b (plan R).working ι)
    (A' : ControlledPacketTests F b (plan R').working ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i)),
    A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketAtom C),
      order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) =
        C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
          a.function.value r'.representative
  /-- The flag atoms are identified at the same order through their own
  evaluations, without full evaluations of the packet's raw atlas.
  Source: 04-calculus.tex:223–231,662–673. -/
  identifies_flag : PacketFlagCoherence C order plan

section Availability

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Later finite requests retain the actual free and ordinary functions.
The numerical anchor can move to the right when a smaller box is entered.
Source: 04-calculus.tex:34–42,67–77; 03-separation.tex:1211–1287. -/
def SamePacketPath {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R') : Prop :=
  T.path.freeLog = U.path.freeLog ∧ T.path.referenceLog = U.path.referenceLog ∧
    T.path.referenceBackground = U.path.referenceBackground ∧
    T.path.uncappedAnchor = U.path.uncappedAnchor ∧ T.path.anchor = U.path.anchor ∧ T.ordinary.value = U.ordinary.value

/-- One actual finite state on a selected path. Its bounds are for that
request only; no constants are shared over its later requests. -/
structure PacketPathState (C : PacketCore Tag F n b) where
  request : PacketRequest m n k b
  family : ControlledPacketTests F b request Unit
  evaluation : ∀ u, PacketEvaluation C (family.test u)
  bounds : DifferentiatedPacketBounds family evaluation

/-- A single continuing path may enlarge its derivative demand before
any join is selected. With a held join the later words are already paid.
Source: 04-calculus.tex:101–107,504–534. -/
def WordsKept (R R' : PacketRequest m n k b) : Prop :=
  R.retainedJoins.Nonempty → R'.derivatives ⊆ R.derivatives

/-- An already paid derivative demand can be read at every retained join. -/
theorem WordsKept.of_subset {R R' : PacketRequest m n k b}
    (words : R'.derivatives ⊆ R.derivatives) : WordsKept R R' :=
  fun _ => words

/-- A joinless state can request every finite word set. -/
theorem WordsKept.of_joinless {R R' : PacketRequest m n k b}
    (joined : R.retainedJoins = ∅) : WordsKept R R' := by
  simp [WordsKept, joined]

/-- An owner at or before a held join can only read previously
announced labels and domain uses. The next band starts at the inner
edge of the held collar, so it needs the same prior coverage. A child
on its parent's fringe has the parent as owner. Terminal coefficients can occur at every
owner. A new normalization on a held domain uses only later rates.
Source: `03-separation.tex:115–119,132–147,191–205,1335–1343`;
`04-calculus.tex:128–134,223–231,505–537`. -/
structure HeldItemsCovered (R Q : PacketRequest m n k b) : Prop where
  labels : ∀ j ∈ R.retainedJoins, ∀ l ∈ Q.labels,
    l.2.1.val ≤ j.val + 1 ∨ l.2.1.val = m → l ∈ R.labels
  uses : ∀ j ∈ R.retainedJoins, ∀ u ∈ Q.domainUses,
    u.owner ≤ j ∨ (u.owner.val = j.val + 1 ∧ u.region = .band) → u ∈ R.domainUses
  normalizations : ∀ j ∈ R.retainedJoins, ∀ r ∈ Q.normalizations,
    r ∈ R.normalizations ∨ ∀ i, i ≤ j → r.exponent i = 0
  /-- A transition at a held join or its entering band has an announced parent. -/
  transitions : ∀ j ∈ R.retainedJoins, ∀ t ∈ Q.transitions, t.band.val ≤ j.val + 1 →
    t ∉ R.transitions → (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ R.labels
  /-- All transitions at or before a held join were already selected. -/
  earlierTransitions : ∀ j ∈ R.retainedJoins, ∀ t ∈ Q.transitions, t.band ≤ j →
    t ∈ R.transitions

/-- The restriction of a label to a given prefix depth. -/
def PacketLabel.atDepth {m : ℕ} (a : PacketLabel m) (d : ℕ) (bound : d ≤ a.1.val) :
    PacketLabel m :=
  ⟨⟨d, bound.trans_lt a.1.isLt⟩, fun i => a.2 ⟨i.val, i.isLt.trans_le bound⟩⟩

/-- The restriction of a deeper label to the band entering a held join. -/
def PacketLabel.enteringPrefix {m : ℕ} (a : PacketLabel m) (j : Fin m)
    (deeper : j.val + 1 < a.1.val) : PacketLabel m :=
  a.atDepth (j.val + 1) deeper.le

/-- At one held join, new deeper labels and transitions read an announced
prefix. An owned use can also read a zero prefix.
Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,280–304. -/
def HeldEntryPrefixes.At (R Q : PacketRequest m n k b) (j : Fin m) : Prop :=
  (∀ x ∈ Q.labels, x ∉ R.labels → ∀ deeper : j.val + 1 < x.2.1.val,
    (x.1, x.2.enteringPrefix j deeper) ∈ R.labels) ∧
  (∀ u ∈ Q.domainUses, u ∉ R.domainUses → u.Owned → j < u.owner →
    let entry := u.label.atDepth (min u.label.1.val (j.val + 1)) (min_le_left _ _)
    entry.2 = 0 ∨ (u.sign, entry) ∈ R.labels) ∧
  (∀ t ∈ Q.transitions, t ∉ R.transitions → ∀ deeper : j.val + 1 < t.band.val,
    (t.sign, PacketLabel.enteringPrefix (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m) j deeper) ∈ R.labels)

/-- Every held join retains its announced entering prefixes. -/
def HeldEntryPrefixes (R Q : PacketRequest m n k b) : Prop :=
  ∀ j ∈ R.retainedJoins, HeldEntryPrefixes.At R Q j

/-- The words, finite items and entering prefixes are paid by the same
previous answer. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158,280–304,504–534. -/
structure HeldDemandsKept (R Q : PacketRequest m n k b) : Prop where
  words : WordsKept R Q
  items : HeldItemsCovered R Q
  entries : HeldEntryPrefixes R Q

theorem HeldDemandsKept.of_joinless {R Q : PacketRequest m n k b} (free : R.retainedJoins = ∅) :
    HeldDemandsKept R Q := by
  have none : ∀ j, j ∉ R.retainedJoins := by simp [free]
  exact ⟨WordsKept.of_joinless free,
    ⟨fun j h => (none j h).elim, fun j h => (none j h).elim, fun j h => (none j h).elim,
     fun j h => (none j h).elim, fun j h => (none j h).elim⟩,
    fun j h => (none j h).elim⟩

/-- A tree of actual finite requests on selected paths. A requested extension
chooses its new finite state, retains the old functions, lifts and joins, and
may move the anchor to the right. Actual target sequences are covered by
controlled initial states. This does not quantify over arbitrary paths having
only finitely many slow jets. Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:34–42,67–77,101–158. -/
structure PacketAvailability (C : PacketCore Tag F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) where
  History : Type
  state : History → PacketPathState C
  /-- Every state's test path follows the explicit free continuation rules of
  the flag paths, with one sequence, backstep and tuning for all free nodes.
  Source: 02-flags.tex:288–336,389–392; 03-separation.tex:106–112,959–977. -/
  free_rules : ∀ h, FollowsFreeRules ((state h).family.test ()).path
  next : ∀ h (R' : PacketRequest m n k b),
    LaterRequestExtension (state h).request R' → HeldDemandsKept (state h).request R' → History
  requested : ∀ h (R' : PacketRequest m n k b) hr words, R'.Refines (state (next h R' hr words)).request
  compatible : ∀ h R' hr words,
    LaterRequestExtension (state h).request (state (next h R' hr words)).request
  initial_joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins
  extension_joins : ∀ h R' hr words, (state (next h R' hr words)).request.retainedJoins = R'.retainedJoins
  clock_expression : ∀ h, ∃ t ∈ (state h).family.threshold.comparisons,
    t.1 = RateExpression.logarithm ⟨m - 1, by have hpos := C.firstBand.isLt; omega⟩
  gap_expressions : ∀ h (j l : Fin m), j < l →
    ∃ t ∈ (state h).family.threshold.comparisons,
      t.1 = RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l))
  same_path : ∀ h R' hr words,
    SamePacketPath ((state h).family.test ()) ((state (next h R' hr words)).family.test ())
  anchor : ∀ h R' hr words,
    ((state h).family.test ()).workingAnchor ≤ ((state (next h R' hr words)).family.test ()).workingAnchor
  lifts : ∀ h R' hr words,
    ((state (next h R' hr words)).evaluation ()).lift = ((state h).evaluation ()).lift
  joins : ∀ h R' hr words sign j, j ∈ (state h).request.retainedJoins →
    ((state (next h R' hr words)).family.test ()).geometry.epsilon j =
      ((state h).family.test ()).geometry.epsilon j ∧
    ∀ u, (((state (next h R' hr words)).family.test ()).geometry.room sign j).start < u →
      (((state h).family.test ()).geometry.room sign j).start < u →
      (((state (next h R' hr words)).family.test ()).geometry.room sign j).good u =
        (((state h).family.test ()).geometry.room sign j).good u
  /-- At a retained join between two bands the next collar, beyond the old start,
  lies in the old collar: later contour choices do not alter the selected inner joins.
  Source: 03-separation.tex:106–112,147–148,203–204,1107–1112. -/
  join_collars : ∀ h R' hr words sign j, j ∈ (state h).request.retainedJoins → j.val + 1 < m →
    ∀ z ∈ (((state (next h R' hr words)).family.test ()).geometry.room sign j).collar,
      (((state h).family.test ()).geometry.room sign j).start < z.re →
        z ∈ (((state h).family.test ()).geometry.room sign j).collar
  /-- The reached state keeps the requested entering-collar window.
  Source: 03-separation.tex:106–112,159–172; 04-calculus.tex:34–42. -/
  collar_window : ∀ h (R' : PacketRequest m n k b) hr words,
    R'.collarWindowConstant ≤ (state (next h R' hr words)).request.collarWindowConstant
  through_anchors : ∀ (R : PacketRequest m n k b)
    (T : PacketTargets C (plan R).working),
      ∃ I : IndependentAnchorTests T (plan R).comparisons,
        ∃ history : ℕ → History, ∀ q,
          (state (history q)).request = (plan R).working ∧
          HEq ((state (history q)).family.test ()) (I.family.test q) ∧
          ((state (history q)).evaluation ()).lift = (I.evaluation q).lift

end Availability

/-- Common angular controls for one original independent anchor family.
The bounds and positive margins precede its members. They are separate
from common geometry constants and vanishing error moduli.
The room starts at the member's working anchor minus the requested backstep.
The path may already be defined earlier. The bound below compares the path
start with the cut and a common time, allowing receding anchors.
Source: 03-separation.tex:91–112,1335–1392 and 04-calculus.tex:36–57. -/
structure UniformAnchorGeometry
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTargets C R} {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests T expressions) where
  start : ℝ
  path_bound : ∀ q, (I.family.test q).path.start ≤
    max ((I.family.test q).workingAnchor - R.backstep) start
  polylogPower : ℕ
  polylog_bound : ∀ q, (I.family.test q).geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ q, (I.family.test q).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ q, (I.family.test q).geometry.sideWeight ≤ sideWeight
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ q j, (I.family.test q).geometry.epsilon j = epsilon j

/-- A selected anchor family uses one scalar value-offset profile for every
ordinary coordinate. The profile is selected with the family and its controls.
Source: 02-flags.tex:338–347; 04-calculus.tex:717–729,743–784;
03-separation.tex:93–112. -/
structure OrdinaryAnchorProfileData {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTargets C R}
    {expressions : List (RateExpression m)} (I : IndependentAnchorTests T expressions) where
  /-- Scalar tests return individually to zero with the finite request's jets.
  Source: 04-calculus.tex:717–729,743–750,775–784. -/
  scalar : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder
  /-- Original rooms lie in the profile's analytic domain.
  Source: 04-calculus.tex:721–722,746–750. -/
  domain : ∀ q sign j, ((I.family.test q).geometry.room sign j).domain ⊆ (scalar q).domain
  /-- The scalar starts before the original anchor's prescribed backstep.
  Source: 04-calculus.tex:768–775. -/
  start : ∀ q, (scalar q).start ≤ (I.family.test q).workingAnchor - R.backstep
  /-- The value offset is attained at the original anchor.
  Source: 04-calculus.tex:717–727. -/
  anchor : ∀ q, (scalar q).value ((I.family.test q).workingAnchor : ℂ) 0 = 1
  /-- Fixed ordinary slack absorbs the complex excess on the actual rooms.
  Source: 04-calculus.tex:775–779. -/
  range : ∀ q sign j z, z ∈ ((I.family.test q).geometry.room sign j).domain →
    ‖(scalar q).value z 0‖ ≤ 2
  /-- One common bump supplies the old vector's complete value offset.
  Source: 04-calculus.tex:725–729,743–744,777–779. -/
  values : ∀ q z i, (I.family.test q).ordinary.value z i = (b i : ℂ) +
    (scalar q).value z 0 *
      ((T.point (I.subsequence q) (Fin.castAdd k i) : ℂ) - (b i : ℂ))
  /-- Common finite Taylor controls are part of this selected family, on each member's forward
  range from the prescribed backstep before its working anchor, with small jets on the windows
  about the working anchor where the profile has value `1`.
  Source: 04-calculus.tex:50–57,746–784. -/
  control : OrdinaryTaylorControlData scalar
    (fun q sign j => ((I.family.test q).geometry.room sign j).domain)
    (fun q => (I.family.test q).workingAnchor - R.backstep)
    (fun q => (I.family.test q).workingAnchor)
    (max R.jetOrder R.taylorOrder)
  /-- The selected scalar profile has the differentiated comparison on the
  original rooms at every later finite Taylor order.
  Source: 04-calculus.tex:46–57,746–784. -/
  scalar_taylor : ∀ M : ℕ, OrdinaryDerivativeTaylor scalar
    (fun q sign j => ((I.family.test q).geometry.room sign j).domain) M
  /-- One bound for the profiles' derivatives on the original rooms, at the points of each
  member's forward range. The old values are the profile times the vanishing offsets `T.point − b`,
  so the family's own derivative bounds do not bound it.
  Source: 04-calculus.tex:46–62,717–729,743–784. -/
  scalar_deriv : ∃ D : ℝ, ∀ q sign j z, z ∈ ((I.family.test q).geometry.room sign j).domain →
    (I.family.test q).workingAnchor - R.backstep ≤ z.re →
    ‖deriv (scalar q).value z‖ ≤ D
  /-- Common finite complex jets on the same selected profiles and original rooms, at the points
  of each member's forward range. The finite request is fixed before the source selects the
  profile.
  Source: 02-flags.tex:352–364; 04-calculus.tex:50–53,751–786. -/
  scalar_complex_jets : ∃ D : ℝ, 0 < D ∧ ∀ (a : ℕ), a ≤ R.jetOrder + 1 →
    ∀ q sign j z, z ∈ ((I.family.test q).geometry.room sign j).domain →
      (I.family.test q).workingAnchor - R.backstep ≤ z.re →
      ‖complexPathJet a (fun w => (scalar q).value w 0) z‖ ≤ D

/-- The original source chooses its actual uniform anchor family and its
continuing histories together. Differentiated bounds concern that SAME
family, rather than an unrelated narrowed response. This is a source
capability; it is not inferred from arbitrary packet data.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
04-calculus.tex:34–77,704–794. -/
structure UniformAnchorProduction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) where
  targets : ∀ R, Nonempty (PacketTargets C (plan R).working)
  produce : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working),
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift

/-- The complexified real affine ordinary subspace through the germ `b` cut
out by finitely many real linear equations. Real coefficients keep it
invariant under conjugation. -/
def OrdinaryConstraint {n : ℕ} (b : Space n) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (w : ComplexSpace n) : Prop :=
  ∀ e, ∑ i, (M e i : ℂ) * (w i - (b i : ℂ)) = 0

/-- Without ordinary inputs every constraint holds. -/
theorem OrdinaryConstraint.of_space_zero {b : Space 0} {p : ℕ} (M : Fin p → Fin 0 → ℝ)
    (w : ComplexSpace 0) : OrdinaryConstraint b M w := by
  intro e
  simp

/-- The anchor production of `UniformAnchorProduction` with every ordinary
test inside a prescribed real affine ordinary subspace through the germ, for
targets in that subspace. Controlled families have arbitrary controlled
ordinary tests, so the source estimates apply to these families. The ordinary
test is a path in the subspace: its value function lies there at every point,
not only on the test's current domain, so a later state on the same path with
a larger domain stays in the subspace.
Source: 04-calculus.tex:34–77,210–241 (ordinary tests are holomorphic paths,
04-calculus.tex:40–41); 05-elimination.tex:724–727. -/
def SubspaceAnchorProduction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) : Prop :=
  ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (plan R).working),
    (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift

/-- For each fixed finite threshold, a single tail of the actual family is
ready on its ENTIRE forward rays from the request's prescribed backstep, with
one unit of extra argument range. The requested threshold uses only this
family's fixed comparison expressions. This is stronger than readiness at
anchors or a separate eventual onset on each member. Backsteps are fixed by
the finite request before its family, so no readiness further back is asked.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:36–52;
02-flags.tex:286–291,366–407. -/
def ControlledPacketTests.UniformForwardThresholds
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) : Prop :=
  ∀ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∀ backstep : ℝ, backstep ≤ R.backstep + 1 → ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ u : ℝ,
      (A.test q).workingAnchor - backstep ≤ u → H.Ready (A.test q).path u

/-- `UniformForwardThresholds` for the thresholds without the anchor clock. A
later family may list the clock `sinceAnchor` (its working anchors moved past
the path anchors); its other thresholds keep this readiness, while the clock
is read on each path.
Source: 03-separation.tex:91–112,1335–1374,1380–1392. -/
def ControlledPacketTests.UniformClockFreeThresholds
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) : Prop :=
  ∀ H : RateThreshold m, H.ClockFree →
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∀ backstep : ℝ, backstep ≤ R.backstep + 1 → ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∀ u : ℝ,
      (A.test q).workingAnchor - backstep ≤ u → H.Ready (A.test q).path u

/-- Uniform forward thresholds give them for the clock-free thresholds. -/
theorem ControlledPacketTests.UniformForwardThresholds.clockFree
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ℕ}
    (h : A.UniformForwardThresholds) : A.UniformClockFreeThresholds :=
  fun H _ hH => h H hH

/-- Common angular controls of an ℕ-indexed controlled test family, as
`UniformAnchorGeometry` for an anchor family: a common start relative to the
anchors and the request's backstep, common powers and side-weight bound, and
the same `ε` for every member. The geometries begin by the path start, by the request's backstep
before the working anchor, or by the common start: a successor family runs on the same
paths with moved working anchors, and its geometries begin near the moved anchors
(`SelectedHistoryFamily.StartFloor`; the later finite request's estimates start farther out on the
same paths, 03-separation.tex:91–98,106–112,1282–1284).
Source: 03-separation.tex:91–112,1335–1374; 02-flags.tex:286–291,581–727. -/
structure UniformFamilyControls {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) where
  start : ℝ
  start_bound : ∀ q, (A.test q).geometry.commonStart ≤
    max (max (A.test q).path.start ((A.test q).workingAnchor - R.backstep)) start
  path_bound : ∀ q, (A.test q).path.start ≤ max ((A.test q).workingAnchor - R.backstep) start
  polylogPower : ℕ
  polylog_bound : ∀ q, (A.test q).geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ q, (A.test q).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ q, (A.test q).geometry.sideWeight ≤ sideWeight
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ q j, (A.test q).geometry.epsilon j = epsilon j

/-- A controlled family of selected histories at one request: an ℕ-indexed
controlled test family with family-level differentiated bounds, uniform
forward thresholds for its clock-free thresholds (every threshold expression is
clock-free or the clock itself), uniform angular controls and
the rate comparison at the given constant, realized on actual
histories of an availability (request, test and lift of each member), as
`UniformForwardAnchorProduction.produce` provides it for a planned request.
Anchors recede.
Source: 03-separation.tex:78–112,1211–1287,1335–1374; 04-calculus.tex:34–77. -/
structure SelectedHistoryFamily {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ) (R : PacketRequest m n k b) where
  family : ControlledPacketTests F b R ℕ
  evaluation : ∀ q, PacketEvaluation C (family.test q)
  bounds : DifferentiatedPacketBounds family evaluation
  history : ℕ → V.History
  request : ∀ q, (V.state (history q)).request = R
  tests : ∀ q, HEq ((V.state (history q)).family.test ()) (family.test q)
  lifts : ∀ q, ((V.state (history q)).evaluation ()).lift = (evaluation q).lift
  forward : family.UniformClockFreeThresholds
  clock_split : ∀ e ∈ family.threshold.comparisons,
    e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor
  controls : UniformFamilyControls family
  anchors_far : Tendsto (fun q => (family.test q).workingAnchor) atTop atTop
  rate : ∀ q (i : Fin m) (u : ℝ), (family.test q).geometry.commonStart < u →
    (family.test q).path.referenceLog i u ≤ rateConstant * (family.test q).path.rate i u

namespace SelectedHistoryFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
  {V : PacketAvailability C plan} {rateConstant : ℝ}

/-- Each state of the family's histories is exactly its member: the request,
the member test and its evaluation; the state's own differentiated bounds are
the availability's (a transported or source-chosen availability selects them per
state), the family's common bounds are `S.bounds`.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77. -/
def Exact {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    Prop :=
  ∀ q, ∃ bounds : DifferentiatedPacketBounds (S.family.reindex (fun _ : Unit => q))
      (fun _ => S.evaluation q),
    V.state (S.history q) =
      { request := R, family := S.family.reindex (fun _ : Unit => q),
        evaluation := fun _ => S.evaluation q, bounds := bounds }

/-- The geometries of late members begin at most two units before the
request's backstep from the working anchor.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:36–52. -/
def StartFloor {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    Prop :=
  ∀ᶠ q in atTop, (S.family.test q).workingAnchor - R.backstep - 2 ≤
    (S.family.test q).geometry.commonStart

/-- A successor family runs on the same paths with the same lifts, its working
anchors moved right by one common `shift` (`PacketTest.reanchor` keeps the
path), and keeps the `ε`, the good contours and the collars of the retained
joins (as `PacketAvailability.same_path`, `lifts`, `joins`, and
`CompatiblePacketEnlargement.collars`): beyond the old room's start every
successor collar point is an old collar point.
Source: 03-separation.tex:91–105,911–919,1211–1287,1380–1392. -/
def Successor {R R' : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R)
    (shift : ℝ) (S' : SelectedHistoryFamily V rateConstant R') : Prop :=
  ∀ q, SamePacketPath (S.family.test q) (S'.family.test q) ∧
    (S'.family.test q).workingAnchor = (S.family.test q).workingAnchor + shift ∧
    (S'.evaluation q).lift = (S.evaluation q).lift ∧
    ∀ sign j, j ∈ R.retainedJoins →
      (S'.family.test q).geometry.epsilon j = (S.family.test q).geometry.epsilon j ∧
      (∀ u, ((S'.family.test q).geometry.room sign j).start < u →
        ((S.family.test q).geometry.room sign j).start < u →
        ((S'.family.test q).geometry.room sign j).good u =
          ((S.family.test q).geometry.room sign j).good u) ∧
      ∀ z ∈ ((S'.family.test q).geometry.room sign j).collar,
        ((S.family.test q).geometry.room sign j).start < z.re →
          z ∈ ((S.family.test q).geometry.room sign j).collar

/-- The ordinary tests are slow on a common strip: from every fixed backstep up to the request's
before the working anchor, on one horizontal strip of fixed width, every
member's ordinary value is defined and its complex derivative is at most
`slope q`, with `slope q → 0`.
Source: 04-calculus.tex:704–790 (eq. calculus-interpolation-family);
03-separation.tex:1148–1166. -/
def SlowStrips {R : PacketRequest m n k b} (S : SelectedHistoryFamily V rateConstant R) :
    Prop :=
  ∀ backstep : ℝ, backstep ≤ R.backstep →
    ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
    ∀ q (z : ℂ), (S.family.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
      z ∈ (S.family.test q).ordinary.domain ∧
        ‖deriv (S.family.test q).ordinary.value z‖ ≤ slope q

end SelectedHistoryFamily

/-- One horizontal-phase bound for a whole ℕ-indexed family: one constant and
one time for every member (the field `AngularGeometry.horizontal_phase` with
common constants). Source: 02-flags.tex:352–364; 03-separation.tex:1335–1374. -/
def UniformHorizontalPhase {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) : Prop :=
  ∃ c U : ℝ, ∀ q sign (j : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain → U < z.re →
    |fderiv ℝ (fun w => (((A.test q).geometry.determination sign j).logarithm j w).im) z 1| ≤
      Real.exp (c * (A.test q).path.referenceLog j z.re)

/-- Every comparison expression of a family's threshold is one of another
family's. Source: 03-separation.tex:91–112. -/
def ExpressionsKept {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (A' : ControlledPacketTests F b R' ℕ) : Prop :=
  ∀ e ∈ A.threshold.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1

/-- A label whose coefficient a later request `R'` may use beyond `R`: a new label pair of
`R'`, the label of a new domain use (it may be a label pair of `R` already), or, for a new
transition, a child below its budget, of the primitive tree at the transition's prefix or of a
background tree at the zero prefix (the new child uses of its finite truncations).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
def PacketRequest.NewLabel {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (R R' : PacketRequest m n k b) (sign : Bool)
    (α : PacketLabel m) : Prop :=
  ((sign, α) ∈ R'.labels ∧ (sign, α) ∉ R.labels) ∨
  (∃ u ∈ R'.domainUses, u ∉ R.domainUses ∧ u.sign = sign ∧ u.label = α) ∨
    ∃ t ∈ R'.transitions, t ∉ R.transitions ∧ ∃ a : ℝ, a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a)

open Classical in
/-- The coefficient domains of the terminal labels in the window of a transition: the children
below its budget of the primitive tree at its prefix, and of the background trees at the zero
prefix, when they are labels of the last band (the transition disjunct of
`PacketRequest.NewLabel`), as a list. The set is finite (finitely many children below the budget:
`PacketTree.children_left_finite`; sheet `transitionWindowDomains_finite`); the list is empty if it
were not. A tool for the item lists of composite cores (the base windows of a base demand).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
def PacketRequest.transitionWindowDomains {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  if h : {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (C.coefficient sign (α.terminalExponent hα)).domain}.Finite then
    h.toFinset.toList
  else []

/-- The coefficient domain of a label pair when it is a label of the last band, as a list. A tool
for the item lists of composite cores.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def PacketRequest.labelTerminalDomains {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  if h : x.2.1 = Fin.last m then [(C.coefficient x.1 (x.2.terminalExponent h)).domain] else []

/-- The request with no items on the room `O`: no labels, joins, uses, words, transitions,
normalizations or requirements, the least controls. A composite core lists the base domains of
one item as those of the preparation of this request with that item added.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def PacketRequest.empty {m n k : ℕ} {b : Space n} (O : OrdinaryRoom n b) :
    PacketRequest m n k b where
  labels := ∅
  retainedJoins := ∅
  domainUses := []
  minimumSideWeight := 1
  minimumSideWeight_positive := one_pos
  maximumJoinEpsilon := fun _ => 1
  maximumJoinEpsilon_positive := fun _ => one_pos
  derivatives := ∅
  derivatives_sublist := SublistClosed.empty
  transitions := []
  normalizations := ∅
  jetOrder := 0
  taylorOrder := 0
  backstep := 1
  backstep_positive := one_pos
  angularBufferPowers := []
  safeIntervalLength := 1
  safeIntervalLength_positive := one_pos
  collarWindowConstant := 1
  collarWindowConstant_positive := one_pos
  ordinary := O

/-- A domain that the core's evaluation of a later request `R'` uses beyond `R` through an item
that `R'` adds: a domain listed for a transition, a label pair or a domain use of `R'` that `R`
lacks (`PacketCore.transitionDomains`, `labelDomains`, `useDomains`: the base domains of a
composite core).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
def PacketRequest.NewItemDomain {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (R R' : PacketRequest m n k b) (U : Set (ComplexSpace n)) :
    Prop :=
  (∃ t ∈ R'.transitions, t ∉ R.transitions ∧ U ∈ C.transitionDomains t) ∨
  (∃ x ∈ R'.labels, x ∉ R.labels ∧ U ∈ C.labelDomains x) ∨
    ∃ u ∈ R'.domainUses, u ∉ R.domainUses ∧ U ∈ C.useDomains u

/-- The ordinary room of `R` fits the later request `R'`: its closure lies in the domain of
the coefficient of every terminal label that `R'` may use beyond `R`, in every ordinary
domain requirement of `R'` beyond those of `R` (the domains its preparations evaluate on,
`PacketRequest.ordinaryDomainRequirements`), and in every domain that the core's evaluation uses
through an item that `R'` adds (`PacketRequest.NewItemDomain`: the base domains of a composite
core).
The labels and requirements of `R` itself are not tested: they are the producer's, whose planned
rooms fit them. The fit is weaker than the source (03-separation.tex:91–105): it does not test the
coefficients of the background atlases, in their own atlases, at the terminal background labels
that `R'` may use; a reader which evaluates a background child in the room takes that from the
clause of the law of a finite list (`Hilbert16.CleanRoom.ListAnswers.fits`).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–313. -/
def OrdinaryRoomFits {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (R R' : PacketRequest m n k b) : Prop :=
  (∀ sign (α : PacketLabel m) (h : α.1 = Fin.last m), PacketRequest.NewLabel C R R' sign α →
    closure R.ordinary.larger ⊆ (C.coefficient sign (α.terminalExponent h)).domain) ∧
  (∀ U ∈ R'.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements →
    closure R.ordinary.larger ⊆ U) ∧
  (∀ U, PacketRequest.NewItemDomain C R R' U → closure R.ordinary.larger ⊆ U)

/-- A new use can request the children of an earlier transition on its
own band or fringe. Source: 03-separation.tex:91–112,1335–1349;
04-calculus.tex:141–158,280–304. -/
def PacketRequest.ActivatesBackgroundTransition {m n k : ℕ} {b : Space n}
    (R R' : PacketRequest m n k b) (l : Fin m) (sign : Bool) (t : TransitionRequest m) : Prop :=
  t.sign = sign ∧ ∃ u ∈ R'.domainUses, u ∉ R.domainUses ∧
    u.backgroundNode = some l ∧ u.sign = sign ∧ u.owner = t.band ∧
    u.label = ⟨t.band.castSucc, t.prefixValues⟩ ∧ (u.region = .band ∨ u.region = .fringe)

/-- A label of the background atlas `l` whose coefficient a later request `R'` may use beyond `R`: for a new
transition, a child below its budget of the background tree of `l` at the zero prefix (the new child uses of its finite
truncations) or at the transition's own prefix (a background use on the band of the transition reads it there: the
finite rules are taken at successive fixed prefixes); the label of a new domain use on the background node `l`;
or a child of a transition at a prefix activated by a new background use. The coefficient belongs to the atlas of `l`.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–57,141–158,280–304`. -/
def NewBackgroundLabel {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (K : PacketCore Tag F n b) (R R' : PacketRequest m n k b) (l : Fin m) (sign : Bool)
    (α : PacketLabel m) : Prop :=
  (∃ t ∈ R'.transitions, t ∉ R.transitions ∧ ∃ a : ℝ, a < max 0 t.budget + 1 ∧
    ∃ j : Fin m, a ∈ (K.backgroundAtlas l).tree.children sign j 0 ∧ α = PacketLabel.child j 0 a) ∨
  (∃ u ∈ R'.domainUses, u ∉ R.domainUses ∧ u.backgroundNode = some l ∧ u.sign = sign ∧ u.label = α) ∨
  (∃ t ∈ R'.transitions, t ∉ R.transitions ∧ t.sign = sign ∧ ∃ a : ℝ, a < max 0 t.budget + 1 ∧
    a ∈ (K.backgroundAtlas l).tree.children sign t.band t.prefixValues ∧
    α = PacketLabel.child t.band t.prefixValues a) ∨
  ∃ t ∈ R'.transitions, R.ActivatesBackgroundTransition R' l sign t ∧
    ∃ a : ℝ, a < max 0 t.budget + 1 ∧
      a ∈ (K.backgroundAtlas l).tree.children sign t.band t.prefixValues ∧
      α = PacketLabel.child t.band t.prefixValues a

/-- The closure of the room of `R` lies in the coefficient domain of each terminal
background label which `R'` may use beyond `R`, in that label's background atlas.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–57,141–158`. -/
def BackgroundRoomFits {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (K : PacketCore Tag F n b) (R R' : PacketRequest m n k b) : Prop :=
  ∀ (l : Fin m) sign (α : PacketLabel m) (h : α.1 = Fin.last m), NewBackgroundLabel K R R' l sign α →
    closure R.ordinary.larger ⊆ ((K.backgroundAtlas l).coefficient sign (α.terminalExponent h)).domain

/-- The ordinary room of a certified family fits all its selected background labels. -/
def CertifiedBackground {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) : Prop :=
  ∀ R S, Certified R S → BackgroundRoomFits C (PacketRequest.empty R.ordinary) R

/-- `R` with its ordinary room replaced by `O`; every other demand and control is kept.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def PacketRequest.withRoom {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b)
    (O : OrdinaryRoom n b) : PacketRequest m n k b :=
  { R with ordinary := O }

/-- Controlled successor families: a later finite request keeping the ordinary
room, whose room fits it (`OrdinaryRoomFits`: the coefficients of the terminal
labels it adds are analytic on the closure of the room; the source fixes the
ordinary neighbourhood first, with slack, inside those finitely many domains),
taken along one controlled family of selected histories, is reached at
one request refining it, chosen first (it retains exactly the requested joins; its ordinary
room may be smaller, a room containing the family's test values, and the old room fits it:
the source shrinks ordinary neighbourhoods finitely often, 03-separation.tex:91–112),
with a common shift threshold `minShift ≥ 0` chosen with it that pays the backstep
the refinement adds (`R''.backstep ≤ R.backstep + minShift`), and then for every
prescribed common shift `shift ≥ minShift` of the working anchors,
on the same paths, ordinary tests and lifts, by one controlled family of
selected histories at that request (with the backstep paid, every moved anchor
clears the new backstep as the old anchor cleared the old one; the common shift threshold
may exceed the backstep payment, because the estimates of the later finite request
may start farther out on the same paths, uniformly as anchors recede, and the early
members of the family need that much more room before their moved anchors:
03-separation.tex:91–98,106–112,1282–1284);
retained joins keep their `ε` and good contours. Each successor state is
exactly its member, the successor geometries of late members begin on the
forward domain of the reached request measured from the moved anchors, the
successor threshold keeps the given expressions and lists the anchor clock,
and its geometries have one horizontal phase bound.
Source: 03-separation.tex:91–105,911–919,1146–1162,1211–1287,1336–1354,1380–1392;
04-calculus.tex:34–77; 02-flags.tex:288–291,352–364. -/
def SuccessorFamilyClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R)
    (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
    OrdinaryRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons,
        t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family

/-- Ordinary probes: on an open real neighborhood of the germ point, every
ordinary value `t` has actual receding targets with ordinary part `t` and a
controlled family of selected histories through them one receding lead `Λ_q`
after the working anchors `a_q` (input at `a_q + Λ_q` = target point,
first-band lift = target lift; path anchors at the working anchors), at a
request with no retained joins whose ordinary room lies in `K`, whose ordinary
tests approach `t` uniformly on every fixed window about the target times
`a_q + Λ_q` (the windows the terminal comparison reads). The source's example
is the exponential return `b + (t − b) e^{−δ_q (z − (a_q + Λ_q))}` with
`δ_q → 0` on the needed right half-strip; any family approaching `t` on the
fixed windows serves, and the common jet bounds on the forward domains are
those of the selected family.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374;
02-flags.tex:288–291,305–320. -/
def ExponentialProbeClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ) (K : Set (ComplexSpace n)) : Prop :=
  ∃ room : Set (Space n), IsOpen room ∧ b ∈ room ∧
    ∀ t ∈ room, ∃ (R : PacketRequest m n k b)
      (S : SelectedHistoryFamily V rateConstant R)
      (targets : PacketTargets C R) (lead : ℕ → ℝ),
      R.retainedJoins = ∅ ∧ R.ordinary.larger ⊆ K ∧ (fun j => (t j : ℂ)) ∈ R.ordinary.smaller ∧
      (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (targets.point q j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = targets.lift q) ∧
      ∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
        |z.re - ((S.family.test q).workingAnchor + lead q)| ≤ r → |z.im| ≤ r →
        ‖(S.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε

/-- Aimed families: through every target sequence of a planned request runs,
along a subsequence of the targets, a controlled family of selected histories
whose paths are anchored at the working anchors `a_q` and pass through the
targets one receding lead `Λ_q → ∞` later (input at `a_q + Λ_q` = target point,
first-band lift = target lift), with ordinary tests slow on a common strip
from every fixed backstep before the working anchors.
Producer: explicit free paths anchored `Λ_q` before the target time `τ_q`, with
the free-rule coefficients (uncapped gap, cap calibration `x₀`, tower
remainder) taken as their values at `τ_q` times `e^{−Λ_q}`, so that the path
passes through the target scales at `τ_q` (Blueprint/FlagCalculus/Paths.lean,
`FreeNodeRule`); `Λ_q` grows slowly enough that `τ_q − Λ_q → ∞` and the cap
conditions at `a_q − B` hold on late members; interpolating ordinary tests
centred at `τ_q` with scale `δ_q`, `δ_q Λ_q → 0`, stay slow on the strips.
Source: 02-flags.tex:288–336,429–487; 04-calculus.tex:704–790;
03-separation.tex:78–112,1131–1166,1288–1299,1335–1374. -/
def AimedFamilyClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working),
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (S : SelectedHistoryFamily V rateConstant (plan R).working),
      StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = T.lift (σ q)) ∧
      S.SlowStrips

/-- Label growth on a family of selected histories at a request-level constant: the labels of
every smaller request `L` with the same controls grow on the family at `growthBound L`, as on the
families that `UniformForwardAnchorProduction.produce` chooses.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
def SelectedHistoryFamily.LabelGrowth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (growthBound : PacketRequest m n k b → ℝ) :
    Prop :=
  ∀ L : PacketRequest m n k b, L.GrowthExtension R →
    PacketLabelGrowth S.family S.evaluation L (growthBound L)

/-- Label growth on a family of selected histories and on each of its member states, at the
labels of every smaller request `L` with the controls of the request `R₀` that the family was
selected for, at `growthBound L`. The family itself sits at a request refining `R₀` (its plan or a
later refinement, whose controls may be higher), as `UniformForwardAnchorProduction.produce` gives
growth at the extensions of the requested `R` on the families and states selected at
`(plan R).working`, and `next_growth` at the extensions of the later request on the states it
reaches.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
def SelectedHistoryFamily.GrowthAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (R₀ : PacketRequest m n k b)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ L : PacketRequest m n k b, L.GrowthExtension R₀ →
    PacketLabelGrowth S.family S.evaluation L (growthBound L) ∧
      ∀ q, PacketLabelGrowth (V.state (S.history q)).family (V.state (S.history q)).evaluation L
        (growthBound L)

/-- A common scalar value-offset profile of a selected family: one-variable ordinary tests `φ q`
on every geometry room of the members, starting by the backstep before the working anchors, with
value `1` at `center q`, bounded by `2` on the rooms, all-order finite Taylor controls on the rooms
and real jet controls, both from the prescribed backstep before the working anchors, and the
ordinary tests are `b + φ q · (x q − b)`. The explicit probe returns
(`x q = t`) and the aimed interpolants (`x q` the ordinary part of the target) have this form;
fixed affine maps and unchanged ordinary tests keep it. A passive lift reads it to place a
passive coordinate on the same profile without a bound on the rank-one linear part.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:1146–1166,1288–1299,1335–1374;
04-calculus.tex:704–790. -/
def SelectedHistoryFamily.ValueOffsetProfile {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (x : ℕ → Space n) (center : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder,
    (∀ q sign j,
      ((S.family.test q).geometry.room sign j).domain ⊆ (φ q).domain) ∧
    (∀ q, (φ q).start ≤ (S.family.test q).workingAnchor - R.backstep) ∧
    (∀ q, (φ q).value (center q : ℂ) 0 = 1) ∧
    (∀ q sign j z,
      z ∈ ((S.family.test q).geometry.room sign j).domain →
        ‖(φ q).value z 0‖ ≤ 2) ∧
    (∀ q z i,
      (S.family.test q).ordinary.value z i =
        (b i : ℂ) + (φ q).value z 0 * ((x q i : ℂ) - (b i : ℂ))) ∧
    ((∀ M : ℕ, Nonempty (OrdinaryTaylorControlData φ
      (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
      (fun q => (S.family.test q).workingAnchor - R.backstep) center M)) ∧
      ScalarForwardRealControls φ (fun q => (S.family.test q).workingAnchor - R.backstep) ∧
      ScalarForwardRoomControls φ
        (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
        (fun q => (S.family.test q).geometry.commonStart)
        (fun q => (S.family.test q).workingAnchor - R.backstep) ∧
      (∀ M : ℕ, OrdinaryDerivativeTaylor φ
        (fun q sign j => ((S.family.test q).geometry.room sign j).domain) M))

/-- A slow value-offset profile of a selected family: `SelectedHistoryFamily.ValueOffsetProfile`
whose scalar tests are also slow on a common strip, as the ordinary tests of `SlowStrips` are:
from every fixed backstep up to the request's before the working anchors, on one horizontal strip
of fixed width,
every scalar test `φ q` is defined and its complex derivative is at most `slope q`, with
`slope q → 0`. The aimed interpolants have it: their value offset is carried by a bump whose
positive derivatives are bounded by its scale on the whole strip, and the scales tend to zero
with a common modulus. A passive lift reads it to keep slow the passive coordinates it places on
the same profile, whose offsets are not small while the ordinary offsets `x q − b` may be.
Source: 04-calculus.tex:704–790 (725–727, 751–752, 773, 782–784); 02-flags.tex:288–336,429–487;
03-separation.tex:1146–1166,1288–1299,1335–1374. -/
def SelectedHistoryFamily.SlowValueOffsetProfile {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R)
    (x : ℕ → Space n) (center : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder,
    (∀ q sign j,
      ((S.family.test q).geometry.room sign j).domain ⊆ (φ q).domain) ∧
    (∀ q, (φ q).start ≤ (S.family.test q).workingAnchor - R.backstep) ∧
    (∀ q, (φ q).value (center q : ℂ) 0 = 1) ∧
    (∀ q sign j z,
      z ∈ ((S.family.test q).geometry.room sign j).domain →
        ‖(φ q).value z 0‖ ≤ 2) ∧
    (∀ q z i,
      (S.family.test q).ordinary.value z i =
        (b i : ℂ) + (φ q).value z 0 * ((x q i : ℂ) - (b i : ℂ))) ∧
    ((∀ M : ℕ, Nonempty (OrdinaryTaylorControlData φ
      (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
      (fun q => (S.family.test q).workingAnchor - R.backstep) center M)) ∧
      ScalarForwardRealControls φ (fun q => (S.family.test q).workingAnchor - R.backstep) ∧
      ScalarForwardRoomControls φ
        (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
        (fun q => (S.family.test q).geometry.commonStart)
        (fun q => (S.family.test q).workingAnchor - R.backstep) ∧
      (∀ M : ℕ, OrdinaryDerivativeTaylor φ
        (fun q sign j => ((S.family.test q).geometry.room sign j).domain) M)) ∧
    ∀ backstep : ℝ, backstep ≤ R.backstep →
      ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
      ∀ q (z : ℂ), (S.family.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
        z ∈ (φ q).domain ∧ ‖deriv (φ q).value z‖ ≤ slope q

/-- A family of selected histories of a transported availability `V'` is the image of a family
`S` of the source availability `V` along a projection `base` of histories: member by member its
history lies over the history of the same member of `S`, so its state is the transported state of
that source member (its request, test and lift are read from that state by the fields `request`,
`tests` and `lifts`), and its threshold lists exactly the comparison expressions of the threshold
of `S`. The source family keeps its common request, its histories and its differentiated bounds.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 02-flags.tex:288–350. -/
def SelectedHistoryFamily.ImageAlong {Tag Tag' : Type} {m n n' k k' : ℕ}
    {F : FlagSignature m k} {F' : FlagSignature m k'} {b : Space n} {b' : Space n'}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {C' : PacketCore Tag' F' n' b'}
    {plan' : ∀ R : PacketRequest m n' k' b', PlannedPacketRequest C' R}
    {V' : PacketAvailability C' plan'} (base : V'.History → V.History)
    {rateConstant rateConstant' : ℝ} {R : PacketRequest m n k b} {R' : PacketRequest m n' k' b'}
    (S : SelectedHistoryFamily V rateConstant R) (S' : SelectedHistoryFamily V' rateConstant' R') :
    Prop :=
  (∀ q, base (S'.history q) = S.history q) ∧
    (∀ e ∈ S.family.threshold.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
    ∀ e ∈ S'.family.threshold.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1

/-- Certified successor families: `SuccessorFamilyClause` along the families that a production
certifies, with the successor family certified again. The certificate is the evidence that the
production attaches to its own families (label growth for a primitive production; for a
transported production, the certified source family it is the image of), so successor families
are asked for only along families that carry that evidence: the source applies the estimates to
selected controlled families with shared finite-request controls.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 02-flags.tex:288–350. -/
def CertifiedSuccessorFamilyClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    R'.ordinary = R.ordinary → OrdinaryRoomFits C R R' →
    BackgroundRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons,
        t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ Certified R'' S'

/-- An unguarded producer serves the requests whose held demands are covered. -/
theorem CertifiedSuccessorFamilyClause.of_unguarded {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    (h :
      ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
        ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
        OrdinaryRoomFits C R R' →
        ∃ R'' : PacketRequest m n k b,
          R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
          R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
          ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
          ∀ shift : ℝ, minShift ≤ shift →
          ∃ S' : SelectedHistoryFamily V rateConstant R'',
          S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
          (∃ t ∈ S'.family.threshold.comparisons,
            t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase S'.family ∧ Certified R'' S') :
    CertifiedSuccessorFamilyClause V rateConstant Certified := by
  intro R S certified R' later _ hroom hfits _
  exact h R S certified R' later hroom hfits

/-- Certified successor families with growth: `CertifiedSuccessorFamilyClause` whose successor
family also carries, on the family and on its member states, the growth of the labels of the
extensions of the later request `R'` that it was selected for (`SelectedHistoryFamily.GrowthAt`,
as `next_growth` on the states it reaches). Transports read this growth on the source successor
families at the source's later request, whose controls their own preparations keep.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:288–304. -/
def CertifiedSuccessorGrowthClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    R'.ordinary = R.ordinary → OrdinaryRoomFits C R R' →
    BackgroundRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons,
        t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ Certified R'' S' ∧ S'.GrowthAt R' growthBound

/-- An unguarded producer serves the requests whose held demands are covered. -/
theorem CertifiedSuccessorGrowthClause.of_unguarded {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    (h :
      ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
        ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
        OrdinaryRoomFits C R R' →
        ∃ R'' : PacketRequest m n k b,
          R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
          R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
          ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
          ∀ shift : ℝ, minShift ≤ shift →
          ∃ S' : SelectedHistoryFamily V rateConstant R'',
          S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
          (∃ t ∈ S'.family.threshold.comparisons,
            t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase S'.family ∧ Certified R'' S' ∧ S'.GrowthAt R' growthBound) :
    CertifiedSuccessorGrowthClause V rateConstant growthBound Certified := by
  intro R S certified R' later _ hroom hfits _
  exact h R S certified R' later hroom hfits

/-- Forget the growth of the successor families. -/
theorem CertifiedSuccessorGrowthClause.toCertifiedSuccessorFamilyClause {Tag : Type}
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    (h : CertifiedSuccessorGrowthClause V rateConstant growthBound Certified) :
    CertifiedSuccessorFamilyClause V rateConstant Certified := by
  intro R S hS R' hext held hord hfits hbackground
  obtain ⟨R'', h1, h2, h3, h4, h5, σ, hσ0, hσb, hshift⟩ := h R S hS R' hext held hord hfits hbackground
  refine ⟨R'', h1, h2, h3, h4, h5, σ, hσ0, hσb, fun shift hshiftσ => ?_⟩
  obtain ⟨S', g1, g2, g3, g4, g5, g6, g7, -⟩ := hshift shift hshiftσ
  exact ⟨S', g1, g2, g3, g4, g5, g6, g7⟩

/-- Certified same-path rebase: `CertifiedSuccessorGrowthClause` for a later request `R'` whose
ordinary room may be smaller than that of `R`. The family's ordinary values on its angular rooms
lie in the larger box of `R'` (the consumer chooses the smaller room around them), and that room
fits `R'` over `R` (`OrdinaryRoomFits` at `R.withRoom R'.ordinary`: the closure of the new larger
box lies in the coefficient domains of the terminal labels `R'` may use beyond `R`, and in its new
ordinary domain requirements). The reached request `R''` refines `R'`, and the room of `R'` fits it.
The source shrinks the ordinary neighbourhood for a later finite request, finitely often, and
continues on the same path; the later fixed-budget estimates hold there eventually, with starts
farther out (03-separation.tex:91–98,106–112; 04-calculus.tex:46–77). With
`R'.ordinary = R.ordinary` this is the successor clause (the values lie in `R.ordinary.larger` by
`PacketTest.full_ordinary_range`). A transport whose base request needs a smaller room than its
own (a section's thin tube, a passive cut room) calls the base production here.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:46–77,288–304. -/
def CertifiedRebaseClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits C (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons,
        t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ Certified R'' S' ∧ S'.GrowthAt R' growthBound

/-- An unguarded producer serves the requests whose held demands are covered. -/
theorem CertifiedRebaseClause.of_unguarded {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    (h :
      ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R), Certified R S →
        ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' →
        (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
          (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
        OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
        ∃ R'' : PacketRequest m n k b,
          R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
          OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
          R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
          ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
          ∀ shift : ℝ, minShift ≤ shift →
          ∃ S' : SelectedHistoryFamily V rateConstant R'',
          S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
          (∃ t ∈ S'.family.threshold.comparisons,
            t.1 = RateExpression.sinceAnchor) ∧
          UniformHorizontalPhase S'.family ∧ Certified R'' S' ∧ S'.GrowthAt R' growthBound) :
    CertifiedRebaseClause V rateConstant growthBound Certified := by
  intro R S certified R' later _ hrange hfits _
  exact h R S certified R' later hrange hfits

/-- Certified ordinary probes: `ExponentialProbeClause` for every regime sequence of the core and
every real affine ordinary subspace through the germ point (given by the equations `M`), for the
values `t` in that subspace: the probe family is certified, its ordinary tests lie in the subspace
(as the exponential return `b + (t − b) e^{−δ_q (z − (a_q + Λ_q))}` does), and the free coordinates
of its targets are read, along a strictly increasing index, from the points of the regime sequence
(the probe targets keep the free coordinates of the reference inputs and replace their ordinary
part by `t`; a smaller product room around a tail of the regime sequence therefore contains them).
Without equations (`p = 0`) this is `ExponentialProbeClause` with the certificate and the free
link; the equations serve exact restriction to an ordinary section, as `subspace_produce`.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374; 02-flags.tex:288–291,305–320;
05-elimination.tex:724–727. -/
def CertifiedProbeClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop)
    (K : Set (ComplexSpace n)) : Prop :=
  ∀ (A : PacketRegimeWitness C) (p : ℕ) (M : Fin p → Fin n → ℝ),
  ∃ room : Set (Space n), IsOpen room ∧ b ∈ room ∧
    ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) →
    ∃ (R : PacketRequest m n k b)
      (S : SelectedHistoryFamily V rateConstant R)
      (targets : PacketTargets C R) (lead : ℕ → ℝ),
      R.retainedJoins = ∅ ∧ R.ordinary.larger ⊆ K ∧ (fun j => (t j : ℂ)) ∈ R.ordinary.smaller ∧
      (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (targets.point q j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = targets.lift q) ∧
      (∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
        |z.re - ((S.family.test q).workingAnchor + lead q)| ≤ r → |z.im| ≤ r →
        ‖(S.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε) ∧
      (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
      Certified R S ∧
      ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
        (fun j => targets.point q (Fin.natAdd n j)) = fun j => A.point (index q) (Fin.natAdd n j)

/-- Certified ordinary probes at a prescribed request: `CertifiedProbeClause` for probe families
selected for a request `R₁` that keeps the controls of a prescribed request `R₀` without retained
joins (`R₀.GrowthExtension R₁`: more labels, a smaller ordinary room, a higher side weight), at a
request `R` refining `R₁`, with the growth of the labels of the extensions of `R₁` on the family
and on its member states (`SelectedHistoryFamily.GrowthAt`). The source fixes the finite request
before its probe family (03-separation.tex:91–98,1146–1166); a transport prescribes the
preparation of its own probe request, so that its histories over the probe states exist (their
source refinement, label growth and side weight are read from `R₀`). The probe family has the
value-offset profile of its return to `t` centred at the target times
(`SelectedHistoryFamily.ValueOffsetProfile`), which a passive lift reads.
Source: 03-separation.tex:91–98,1146–1166,1288–1299,1335–1374; 04-calculus.tex:288–304. -/
def CertifiedRequestProbeGrowthClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop)
    (K : Set (ComplexSpace n)) : Prop :=
  ∀ (A : PacketRegimeWitness C) (p : ℕ) (M : Fin p → Fin n → ℝ) (R₀ : PacketRequest m n k b),
  R₀.retainedJoins = ∅ →
  ∃ room : Set (Space n), IsOpen room ∧ b ∈ room ∧
    ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) →
    ∃ (R₁ R : PacketRequest m n k b)
      (S : SelectedHistoryFamily V rateConstant R)
      (targets : PacketTargets C R) (lead : ℕ → ℝ),
      R₀.GrowthExtension R₁ ∧ R₁.Refines R ∧
      R.retainedJoins = ∅ ∧ R.ordinary.larger ⊆ K ∧ (fun j => (t j : ℂ)) ∈ R.ordinary.smaller ∧
      (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (targets.point q j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = targets.lift q) ∧
      (∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop, ∀ z : ℂ,
        |z.re - ((S.family.test q).workingAnchor + lead q)| ≤ r → |z.im| ≤ r →
        ‖(S.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε) ∧
      (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
      Certified R S ∧ S.GrowthAt R₁ growthBound ∧
      S.ValueOffsetProfile (fun _ => t) (fun q => (S.family.test q).workingAnchor + lead q) ∧
      ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
        (fun j => targets.point q (Fin.natAdd n j)) = fun j => A.point (index q) (Fin.natAdd n j)

/-- Forget the prescribed request, the growth and the value-offset profile of the probe families,
at one prescribed request without retained joins. -/
theorem CertifiedRequestProbeGrowthClause.toCertifiedProbeClause {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    {K : Set (ComplexSpace n)}
    (h : CertifiedRequestProbeGrowthClause V rateConstant growthBound Certified K)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅) :
    CertifiedProbeClause V rateConstant Certified K := by
  intro A p M
  obtain ⟨room, hopen, hb, hroom⟩ := h A p M R₀ hR₀
  refine ⟨room, hopen, hb, fun t ht hM => ?_⟩
  obtain ⟨_, R, S, targets, lead, -, -, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -, -,
    c13⟩ := hroom t ht hM
  exact ⟨R, S, targets, lead, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩

/-- Certified aimed families: `AimedFamilyClause` for target sequences whose ordinary parts lie in
a real affine ordinary subspace through the germ point (given by the equations `M`), with the
aimed family certified and its ordinary tests in that subspace (as the interpolants
`b + (x_q − b) φ_q(z)` centred at the target times are). Without equations (`p = 0`) this is
`AimedFamilyClause` with the certificate.
Source: 02-flags.tex:288–336,429–487; 04-calculus.tex:704–790;
03-separation.tex:78–112,1131–1166,1288–1299,1335–1374; 05-elimination.tex:724–727. -/
def CertifiedAimedFamilyClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop :=
  ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (plan R).working),
    (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (S : SelectedHistoryFamily V rateConstant (plan R).working),
      StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = T.lift (σ q)) ∧
      S.SlowStrips ∧ (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
      Certified (plan R).working S

/-- Certified aimed families with growth: `CertifiedAimedFamilyClause` whose aimed family also
carries, on the family and on its member states, the growth of the labels of the extensions of the
requested `R` (`SelectedHistoryFamily.GrowthAt`), as `UniformForwardAnchorProduction.produce` gives
it on the families it selects at `(plan R).working`, and the slow value-offset profile of its interpolants through the ordinary parts of
the targets, centred at the target times (`SelectedHistoryFamily.SlowValueOffsetProfile`).
Source: 02-flags.tex:288–336,429–487; 04-calculus.tex:288–304,704–790;
03-separation.tex:78–112,1131–1166,1288–1299,1335–1374; 05-elimination.tex:724–727. -/
def CertifiedAimedGrowthClause {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop :=
  ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (plan R).working),
    (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (S : SelectedHistoryFamily V rateConstant (plan R).working),
      StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
      (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (S.evaluation q).lift true C.firstBand = T.lift (σ q)) ∧
      S.SlowStrips ∧ (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
      Certified (plan R).working S ∧ S.GrowthAt R growthBound ∧
      S.SlowValueOffsetProfile (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (S.family.test q).workingAnchor + lead q)

/-- Forget the growth and the value-offset profile of the aimed families. -/
theorem CertifiedAimedGrowthClause.toCertifiedAimedFamilyClause {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    (h : CertifiedAimedGrowthClause V rateConstant growthBound Certified) :
    CertifiedAimedFamilyClause V rateConstant Certified := by
  intro p M R T hT
  obtain ⟨σ, lead, S, c1, c2, c3, c4, c5, c6, c7, c8, c9, -, -⟩ := h p M R T hT
  exact ⟨σ, lead, S, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

/-- The family clauses of uniform forward anchor production, along the families certified by
`Certified`: controlled successor families for later requests keeping the ordinary room (at every
shift from a common shift threshold chosen with the reached request, which pays the added backstep), ordinary
probes inside every compact neighborhood of the germ point along every regime sequence at every
prescribed request without retained joins, and aimed slow families through the targets of planned
requests, the probes and aimed families inside every real affine ordinary subspace through the germ
point that contains their values, and successor families on the same paths at later requests
with a smaller ordinary room containing the family's values (the same-path rebase), each returning
certified families with the label growth, at `growthBound`, of the request they were selected for
(on the families and on their states).
Source: 03-separation.tex:91–112,1131–1166,1211–1299,1335–1374;
04-calculus.tex:46–77,288–304,704–790. -/
structure ForwardFamilyClauses {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop) :
    Prop where
  successors : CertifiedSuccessorGrowthClause V rateConstant growthBound Certified
  probes : ∀ K : Set (ComplexSpace n), IsCompact K → K ∈ 𝓝 (fun j => (b j : ℂ)) →
    CertifiedRequestProbeGrowthClause V rateConstant growthBound Certified K
  aimed : CertifiedAimedGrowthClause V rateConstant growthBound Certified
  /-- Same-path rebase to a smaller ordinary room containing the family's values.
  Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
  rebase : CertifiedRebaseClause V rateConstant growthBound Certified

/-- The original source chooses its actual uniform anchor family, its common
angular geometry, its uniform forward-ray threshold readiness certificate, and
its continuing histories together on that SAME family. On that family the
labels of every smaller request `L` with the same controls grow at the
request-level constant `growthBound L`. This constant depends on `L` alone: it
is not changed by added labels, uses or transitions, a smaller ordinary room,
a raised side weight, or the target sequence, so finite truncations and the
fringe narrowing can be chosen from it before the family. It reads only the
shape of `L`, its labels, domain uses, transitions and words
(`growthBound_sameShape`), which is all that label growth reads of `L`: the
constant of a fixed raw label is fixed before the fringe is narrowed for the
finite list of outer labels (04-calculus.tex:296–304).
The same constant serves the selected states themselves: each state of the
chosen histories, and each state that a later request `R'` reaches, carries
growth of the labels of every `L` with the controls of the request it was
selected for. A side weight raised for a later request can therefore be chosen
from `growthBound` before that state is selected.
One real rate constant `rateConstant` bounds `f_i ≤ rateConstant · f_i'` on the
rooms of every chosen family of every request. It does not depend on the
request, in particular not on its backstep, so a backstep reducing the
reference logarithms by a prescribed factor is fixed in the request before its
family is chosen. This is the source's constant: the lower bound `c f_i ≤ f_i'`
holds with `c = 1/2` after going sufficiently far for any chosen fixed backstep
(uncapped terms and caps have logarithmic derivative at least one, dependent
leading terms and the `T` terms logarithmic derivatives tending to infinity), and a
backstep `B ≥ 2 log R` then reduces every `f_i` by the factor `R`
(02-flags.tex:501–508); the growth argument chooses its backstep from this common
lower bound (03-separation.tex:1378–1381). The request enters only through how far
out the bound holds, which the chosen families meet on their rooms: their anchors
recede, and their rooms begin a fixed backstep before them.
The estimates are uniform on controlled families, whose ordinary tests are
arbitrary controlled holomorphic paths. In particular, when the targets lie in
a real affine ordinary subspace through the germ, the same production is
available with every ordinary test inside that subspace and a common scalar
value-offset profile selected with the same family (`subspace_produce`;
`produce` is its case without equations): each test's ordinary value function
lies in the subspace at every point, so the states that `V.next` reaches on
the same path stay in it. Exact restriction to an ordinary coordinate section
uses exactly these families.
Source: 03-separation.tex:78–112,1211–1287,1335–1381;
02-flags.tex:366–407,382–387,501–508,581–727; 04-calculus.tex:34–77,210–241,288–304,704–794;
05-elimination.tex:724–727. -/
structure UniformForwardAnchorProduction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) where
  targets : ∀ R, Nonempty (PacketTargets C (plan R).working)
  growthBound : PacketRequest m n k b → ℝ
  /-- The growth constant reads only the shape of the smaller request (labels, domain uses,
  transitions and words), not its room, side weight or numerical controls.
  Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
  growthBound_sameShape : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    growthBound L = growthBound L'
  rateConstant : ℝ
  rateConstant_positive : 0 < rateConstant
  produce : ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working),
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (growthBound L)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family (V.state (history q)).evaluation L
            (growthBound L)
  next_growth : ∀ (h : V.History) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension (V.state h).request R')
    (words : HeldDemandsKept (V.state h).request R') (L : PacketRequest m n k b),
    L.GrowthExtension R' →
      PacketLabelGrowth (V.state (V.next h R' hr words)).family
        (V.state (V.next h R' hr words)).evaluation L (growthBound L)
  subspace_produce : ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets C (plan R).working),
    (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (growthBound L)) ∧
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth (V.state (history q)).family (V.state (history q)).evaluation L
            (growthBound L)
  /-- The families of selected histories that this production certifies: the families it
  selects itself, with the evidence attached to them (for a primitive production the label
  growth of its families; for a transported production, the certified source family that a
  family is the image of, `UniformForwardAnchorProduction.TransportCertificate`).
  Source: 03-separation.tex:91–112,1211–1287,1335–1354; 02-flags.tex:288–350. -/
  certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop
  /-- The selected room fits the background coefficients of the certified request.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
  certified_background : CertifiedBackground certified
  /-- On a certified room the ordinary fit of a later request pays its background
  fit. A chart room lies in every background coefficient domain; a transported
  family reads the later request, prepared on its certified source family.
  Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304. -/
  certified_background_later : ∀ (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily V rateConstant R), certified R S →
    ∀ Q : PacketRequest m n k b, LaterRequestExtension R Q → HeldDemandsKept R Q →
      OrdinaryRoomFits C (R.withRoom Q.ordinary) Q →
      BackgroundRoomFits C (R.withRoom Q.ordinary) Q
  /-- On certified families the labels grow at the request-level constant `growthBound`.
  Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
  certified_growth : ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R),
    certified R S → S.LabelGrowth growthBound
  /-- Controlled successor families, exponential ordinary probes and aimed slow
  families, at the rate constant of this production, along certified families, with the label
  growth at `growthBound` of the requests they are selected for.
  Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374; 04-calculus.tex:288–304. -/
  forward_families : ForwardFamilyClauses V rateConstant growthBound certified

/-- The certificate of a transported production: a family of selected histories of the
transported availability `V'` is certified when it is the image along the history projection
`base` (`SelectedHistoryFamily.ImageAlong`) of a family that the source production certifies,
and its labels grow at the transported request-level constant `growthBound'`. The source family
supplies the common source request, the source histories and the source differentiated bounds.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:288–304. -/
def UniformForwardAnchorProduction.TransportCertificate {Tag Tag' : Type} {m n n' k k' : ℕ}
    {F : FlagSignature m k} {F' : FlagSignature m k'} {b : Space n} {b' : Space n'}
    {C : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {C' : PacketCore Tag' F' n' b'}
    {plan' : ∀ R : PacketRequest m n' k' b', PlannedPacketRequest C' R}
    {V' : PacketAvailability C' plan'} (base : V'.History → V.History) (rateConstant' : ℝ)
    (growthBound' : PacketRequest m n' k' b' → ℝ) (R' : PacketRequest m n' k' b')
    (S' : SelectedHistoryFamily V' rateConstant' R') : Prop :=
  (∃ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R),
      S.ImageAlong base S' ∧ U.certified R S) ∧ S'.LabelGrowth growthBound'

/-- Forget the forward-ray threshold readiness certificate to obtain the
underlying `UniformAnchorProduction`. -/
theorem UniformForwardAnchorProduction.toUniformAnchorProduction
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    UniformAnchorProduction C plan V where
  targets := U.targets
  produce := fun R T => by
    obtain ⟨I, hB, hG, _, _, _, history, hhist⟩ := U.produce R T
    exact ⟨I, hB, hG, history, fun q => ⟨(hhist q).1, (hhist q).2.1, (hhist q).2.2.1⟩⟩

/-- Request-level label growth on every controlled anchor family of every
finite request, at a constant depending only on the smaller request. Sources
whose labels have explicit growth supply it for all families at once.
Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def UniformAnchorLabelGrowth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (T : PacketTargets C (plan R).working)
    (I : IndependentAnchorTests T (plan R).comparisons) (L : PacketRequest m n k b),
    L.GrowthExtension R → PacketLabelGrowth I.family I.evaluation L (growthBound L)

private theorem availabilityRefinesTrans {m n k : ℕ} {b : Space n}
    {R O Q : PacketRequest m n k b} (hRO : R.Refines O) (hOQ : O.Refines Q) :
    R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

/-- Request-level label growth on every selected state of an availability
tree: the labels of every request `L` refined by the state's request grow at
`growthBound L`. Sources whose labels have explicit growth supply it for every
state at once; it gives the state growth of `UniformForwardAnchorProduction`.
Source: 03-separation.tex:93–103,1211–1287; 04-calculus.tex:288–304. -/
def AvailabilityLabelGrowth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (h : V.History) (L : PacketRequest m n k b), L.Refines (V.state h).request →
    PacketLabelGrowth (V.state h).family (V.state h).evaluation L (growthBound L)

/-- Growth on every state gives growth on the states reached by later requests. -/
theorem AvailabilityLabelGrowth.next
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {growthBound : PacketRequest m n k b → ℝ}
    (hV : AvailabilityLabelGrowth V growthBound)
    (h : V.History) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension (V.state h).request R')
    (words : HeldDemandsKept (V.state h).request R') (L : PacketRequest m n k b)
    (hL : L.GrowthExtension R') :
    PacketLabelGrowth (V.state (V.next h R' hr words)).family
      (V.state (V.next h R' hr words)).evaluation L (growthBound L) :=
  hV _ L (availabilityRefinesTrans hL.refines (V.requested h R' hr words))

/-- Growth on every state gives growth on a state selected for the plan of `R`. -/
theorem AvailabilityLabelGrowth.planned
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {growthBound : PacketRequest m n k b → ℝ}
    (hV : AvailabilityLabelGrowth V growthBound)
    (h : V.History) (R : PacketRequest m n k b)
    (hreq : (V.state h).request = (plan R).working) (L : PacketRequest m n k b)
    (hL : L.GrowthExtension R) :
    PacketLabelGrowth (V.state h).family (V.state h).evaluation L (growthBound L) :=
  hV h L (availabilityRefinesTrans hL.refines (hreq ▸ (plan R).refines))

/-- The earlier admission for a working request with a nonnegative reserve.
Source: 04-calculus.tex:36–58,795–856. -/
def PacketRequest.familyAdmission {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) (reserve : ℝ) (nonnegative : 0 ≤ reserve) :
    PacketRequest m n k b :=
  W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)

theorem PacketRequest.refines_familyAdmission {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    W.Refines (W.familyAdmission reserve nonnegative) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, subset_rfl, le_rfl, le_rfl, le_add_of_nonneg_right nonnegative, subset_rfl, subset_rfl, fun _ h => h⟩

theorem PacketRequest.familyAdmission_zero {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) : W.familyAdmission 0 le_rfl = W := by
  unfold PacketRequest.familyAdmission PacketRequest.withBackstep
  simp only [add_zero]

/-- The angular and carried reading of a family admitted at the prescribed
longer backstep. Source: 04-calculus.tex:36–58,663–673,768–790. -/
def FamilyAdmittedAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (carrier : FamilyCarrier C) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) (reserve : ℝ) : Prop :=
  A.InAngularRooms ∧ carrier.Carries A ∧
    PreparedBefore (fun B => B.InAngularRooms ∧ carrier.Carries B) A reserve

/-- At reserve zero the working family itself is its admitted reference. -/
theorem familyAdmittedAt_zero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (carrier : FamilyCarrier C) {W : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b W ι) :
    FamilyAdmittedAt carrier A 0 ↔ A.InAngularRooms ∧ carrier.Carries A := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  have read {Q : PacketRequest m n k b} (same : Q = W) (fit : W.Refines Q) :
      ∃ B : ControlledPacketTests F b Q ι,
        (B.InAngularRooms ∧ carrier.Carries B) ∧ ∀ i, A.test i = (B.test i).weaken fit := by
    subst Q
    exact ⟨A, h, fun i => ((A.test i).weaken_self fit).symm⟩
  have same := W.familyAdmission_zero
  obtain ⟨B, admitted, reads⟩ := read same (W.refines_familyAdmission le_rfl)
  exact ⟨le_rfl, ⟨⟨B, admitted, reads⟩⟩⟩

#print axioms familyAdmittedAt_zero

/-- Full differentiated packet data. Its test supply prevents replacing the
independent-tests requirement by a vacuous selected collection. All estimates
still concern one finite request at a time; the raw atlas remains fixed.
The estimates of a finite request are uniform on every controlled family
covering its planned comparisons in the rooms the data asks (`familyRooms`, every
family unless the data says otherwise): given only the retained determinations of
its members (lifts, backgrounds, logarithms, background-atlas raws, cutoffs),
the packet's raws are evaluated along a narrowed family, with bounds whose
transitions use the planned truncations (`planned_response`).
Source: 03-separation.tex:62–220 (78–86, 91–105: estimates along every
independent test of the request, after finitely many narrowings);
04-calculus.tex:34–77,90–158 (93–96: raw labels are local functions of the
inputs, fixed by the retained determinations; 108–122: bounds at the controlled
inputs, uniform on controlled families), 210–241. -/
structure PacketData {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) where
  regime : PacketRegimeWitness C
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  coherenceOrder : ℕ
  coherence : PacketCoherence C coherenceOrder plan
  availability : PacketAvailability C plan
  uniform_forward_anchors : UniformForwardAnchorProduction C plan availability
  ordinary_room : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger →
    t ∈ C.ordinaryDomain
  independent_tests : ∀ (R : PacketRequest m n k b)
    (targets : PacketTargets C (plan R).working),
    Nonempty (IndependentAnchorTests targets (plan R).comparisons)
  /-- The controlled families on which the planned responses are asked: a controlled family is
  taken after the finite request has fixed its angular rooms and backsteps, so data whose
  estimates hold only on such rooms say so here (chart-backed data: every test in the chart rooms,
  `∀ i, ChartTestRooms E (A.test i)`; a transport: its base predicate on the family it hands to the
  base); every other data takes every family.
  Source: 04-calculus.tex:46–52. -/
  familyRooms : ∀ (R : PacketRequest m n k b) (ι : Type),
    ControlledPacketTests F b (plan R).working ι → Prop := fun _ _ _ => True
  planned_response : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    A.Covers (plan R).comparisons → familyRooms R ι A →
    ∀ E : ∀ i, PacketFlagEvaluation C (A.test i), FlagPacketResponse A E
  planned_transition : ∀ R ι A h hr E t ht,
    ((planned_response R ι A h hr E).bounds.transition t ht).truncation = (plan R).truncation t ht
  /-- Preserve the chosen background cut on each requested transition.
  Source: 04-calculus.tex:46–77,141–158,280–304. -/
  planned_background : ∀ R ι A h hr E l sign j t ht matchAt,
    ((planned_response R ι A h hr E).bounds.background_transition l sign j t ht matchAt).truncation =
      (plan R).backgroundTruncation l sign j t ht matchAt
  /-- The growth constants of a planned response are those of its request, as
  on the anchor families: constants depend only on the finite request and are
  common to all its controlled families (03-separation.tex:93–100;
  04-calculus.tex:46–77,228–231). -/
  planned_growth : ∀ R ι A h hr E (L : PacketRequest m n k b), L.GrowthExtension R →
    PacketLabelGrowth (planned_response R ι A h hr E).family
      (planned_response R ι A h hr E).evaluation L (uniform_forward_anchors.growthBound L)
  /-- The chart of the data: its real room, its real backgrounds and the bound of the side powers
  are fixed before every finite request. The chart of the core itself is the default.
  The bare record does not say that the data's own anchor families (`availability.through_anchors`)
  are carried by this chart (03-separation.tex:78–112); a reader which uses it takes it from the clause
  `Hilbert16.CleanRoom.FrameDatum.anchors`, which the frame datum's tracked histories pay
  (`Hilbert16.CleanRoom.JointGrowth.OwnAnswers.trackedHistories_carriedTargets`).
  Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
  carrier : FamilyCarrier C := FamilyCarrier.own C
  /-- The extra backstep at which a family is admitted to a working request. -/
  familyReserve : PacketRequest m n k b → ℝ := fun _ => 0
  familyReserve_nonnegative : ∀ R, 0 ≤ familyReserve R := by
    intro R
    exact le_rfl
  /-- The chart's working-room promise reads a family with its earlier
  admission. Source: 04-calculus.tex:36–58,663–673,768–790. -/
  familyRooms_angular : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    FamilyAdmittedAt carrier A (familyReserve R) →
    (∀ i, PacketFlagEvaluation C (A.test i)) → familyRooms R ι A := by
    intro R ι A admitted Ev
    first
    | exact True.intro
    | exact (‹PacketData _›).familyRooms_angular R ι A admitted Ev

/-- Both packet responses and their complex continuation read the earlier
admission of the working family. -/
abbrev PacketData.Admits {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) (R : PacketRequest m n k b)
    {ι : Type} (A : ControlledPacketTests F b (D.plan R).working ι) : Prop :=
  FamilyAdmittedAt D.carrier A (D.familyReserve R)

/-- The finite selected histories belonging to full packet data. -/
abbrev PacketPathSupply {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) := PacketAvailability C D.plan

/-- Full packet data supplies later finite requests on the selected paths. -/
def PacketData.pathSupply {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) : PacketPathSupply C D := D.availability

/-- A planned response uses every retained child of each of its transitions on the fringe of
the transition band: its truncations are the planned ones, whose child uses the plan fixes.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:141–158,291–304. -/
theorem PacketData.planned_transition_child_use {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (D.plan R).working ι)
    (hcov : A.Covers (D.plan R).comparisons) (hrooms : D.familyRooms R ι A)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (t : TransitionRequest m)
    (ht : t ∈ (D.plan R).working.transitions) (a : ℝ)
    (ha : a ∈ ((D.planned_response R ι A hcov hrooms E).bounds.transition t ht).truncation.terms) :
    ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
      backgroundNode := none, owner := t.band, region := .fringe} : PacketDomainUse m) ∈
        (D.plan R).working.domainUses := by
  rw [D.planned_transition] at ha
  exact (D.plan R).child_use t ht a ha

end Hilbert16.Blueprint
