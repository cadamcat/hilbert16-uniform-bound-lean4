import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailDataTransport
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestFrameSources
/-! # Transport of selected later-tail bounds on a common packet frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter
open private castLiftedRepresentative_domain castLiftedRepresentative_tag castLiftedRepresentative_value
  from Hilbert16.Blueprint.FlagCalculus.TailDataTransport

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation Q T} {E' : PacketEvaluation C T}

/-- The selected later raw evaluation is unchanged when its carrier is
read on the same test and at the same band lifts. -/
def LaterTailEvaluation.withContext {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
    (L : LaterTailEvaluation V E) (lifts : E.lift = E'.lift) : LaterTailEvaluation V E' where
  __ := L
  lift := fun sign j α valid => (L.lift sign j α valid).trans (congrFun (congrFun lifts sign) j)

/-- Stricter ready comparisons and a larger common growth constant keep
all the exact safe-column bounds. -/
def SafeColumn.raiseControls {H H' : RateThreshold m} {K K' u : ℝ} (S : SafeColumn E H K u)
    (ready : ∀ v, H'.Ready T.path v → H.Ready T.path v) (constant : K ≤ K') : SafeColumn E H' K' u where
  growth sign j α word hw z hz hzu hr demand :=
    (S.growth sign j α word hw z hz hzu ⟨hr.1,ready _ hr.2⟩ demand).trans
      (mul_le_mul_of_nonneg_right constant (T.geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)).le)
  entering sign j hj α exceptional word hw z collar dom hr demand dist :=
    (S.entering sign j hj α exceptional word hw z collar dom ⟨hr.1,ready _ hr.2⟩ demand dist).trans
      (mul_le_mul_of_nonneg_right constant (T.geometry.scale_re_positive le_rfl dom).le)
  background_growth sign j α l requested word hw z hz hzu hr demand :=
    (S.background_growth sign j α l requested word hw z hz hzu ⟨hr.1,ready _ hr.2⟩ demand).trans
      (mul_le_mul_of_nonneg_right constant (T.geometry.scale_re_positive le_rfl (BandRoom.belowSide_subset_domain _ hz)).le)
  background_entering sign j hj α l requested exceptional word hw z collar dom hr demand dist :=
    (S.background_entering sign j hj α l requested exceptional word hw z collar dom ⟨hr.1,ready _ hr.2⟩ demand dist).trans
      (mul_le_mul_of_nonneg_right constant (T.geometry.scale_re_positive le_rfl dom).le)

/-- The source term and its active cutoff stay fixed on a stricter
ready comparison list. -/
def PacketSource.raiseThreshold {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (S : PacketSource E sign j H) (ready : ∀ v, H'.Ready T.path v → H.Ready T.path v) : PacketSource E sign j H' where
  __ := S
  cost_comparison := fun z hz hr active => S.cost_comparison z hz (ready _ hr) active
  cost_positive := fun z hz hr active => S.cost_positive z hz (ready _ hr) active
  estimate := fun z hz hr => S.estimate z hz (ready _ hr)

variable {start : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {eval : ∀ i, PacketEvaluation Q (A.test i)} {eval' : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, LaterTailEvaluation V (eval i)} {t : TransitionRequest m} {H H' : RateThreshold m} {K K' : ℝ}

/-- A fixed actual differentiated remainder reads the same logarithm
and the same selected parent and child representatives in the common
carrier. Tightening its ready threshold only restricts the interval. -/
def LaterTailTransition.withContext (X : LaterTailTransition V A eval L t H K)
    (lifts : ∀ i, (eval i).lift = (eval' i).lift)
    (log : Q.logarithm = C.logarithm)
    (ready : ∀ i v, H'.Ready (A.test i).path v → H.Ready (A.test i).path v)
    (constant : K ≤ K') :
    LaterTailTransition V A eval' (fun i => (L i).withContext (lifts i)) t H' K' where
  truncation := X.truncation
  remainder := X.remainder
  local_remainder := fun i z hz => by
    have original : z ∈ (A.test i).admittedRegion H t.sign t.band .fringe :=
      ⟨hz.1,hz.2.1,ready i _ hz.2.2⟩
    obtain ⟨U,parent,child,rate,opened,point,parentDomain,parentTag,childDomain,rateDomain,rateTag,formula⟩ :=
      X.local_remainder i z original
    have eq : Q.logarithm t.sign t.band t.band = C.logarithm t.sign t.band t.band :=
      congrFun (congrFun (congrFun log t.sign) t.band) t.band
    let r : (C.logarithm t.sign t.band t.band).Representative := eq ▸ rate
    have liftEq := congrFun (congrFun (lifts i) t.sign) t.band
    refine ⟨U,parent,child,r,opened,point,parentDomain,parentTag.trans liftEq,childDomain,?_,?_,?_⟩
    · intro y hy
      change y ∈ (C.logarithm t.sign t.band t.band).domain (eq ▸ rate)
      rw [castLiftedRepresentative_domain]
      exact rateDomain hy
    · change (C.logarithm t.sign t.band t.band).tag (eq ▸ rate) = _
      rw [castLiftedRepresentative_tag]
      exact rateTag.trans liftEq
    · intro word
      simpa only [r,castLiftedRepresentative_value] using formula word
  estimate := fun i word hw z hz =>
    (X.estimate i word hw z ⟨hz.1,hz.2.1,ready i _ hz.2.2⟩).trans
      (mul_le_mul_of_nonneg_right constant (Real.exp_pos _).le)

#print axioms SafeColumn.raiseControls
#print axioms LaterTailTransition.withContext

end Hilbert16.Blueprint
