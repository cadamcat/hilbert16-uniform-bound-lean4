import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The real estimates of a square over a whole far region

When the atlases of the packets of a square are read over whole far regions, the real equation is close to
its limit at every far point, its ordinary derivatives are bounded, and its free derivatives are smaller
than every power of the earliest free scale in them. These estimates hold in particular at the far columns
of all tuned families.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The estimates of the real square equation at one real point.
Source: `04-calculus.tex:540–605,675–687`. -/
structure SquareRealRead (S : CoreSquare P) (d : ℕ) (M weight ε : ℝ) (z : Space ((n + k) + q))
    (logs : Fin k → ℝ) (x : ComplexSpace (n + q)) : Prop where
  room : z ∈ squareRealDomain S
  value : ∀ c, ‖(S.equation z c : ℂ) - ((P.equation c).coefficient true 0).value x‖ ≤ ε
  ordinary : ∀ a ≤ d, ∀ word : Fin a → Fin ((n + k) + q), (∀ j, word j ∉ range (timePacketFreeSlots n k q)) →
    ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ M
  free : ∀ a ≤ d, ∀ (word : Fin a → Fin ((n + k) + q)) l, (∃ j, word j = timePacketFreeSlots n k q l) →
    (∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s) →
    Real.exp (weight * logs l) *
      ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j))‖ ≤ ε

/-- The real square is read over whole far regions, with one neighbourhood and one bound for each order.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/
def RegionReads (S : CoreSquare P) : Prop :=
  ∀ d : ℕ, ∃ (N : Set (Space (n + q))) (M : ℝ), IsOpen N ∧ Fin.append b u ∈ N ∧ 0 < M ∧
    ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v)

/-- The real square is read at the far columns of all tuned families.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
def PointReads (S : CoreSquare P) : Prop :=
  ∀ d : ℕ, ∃ (N : Set (Space (n + q))) (jets : ℕ), IsOpen N ∧ Fin.append b u ∈ N ∧
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
      (∀ i, TunedFreeRules (A.test i).path) →
      ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
          FreeRay S.context (A.test i).path lower → far.Ready (A.test i).path t →
          ∀ v ∈ N, ∀ z : Space ((n + k) + q),
            squareRealProjection n k q z = Fin.append v (pathFreePoint (A.test i).path t) →
            SquareRealRead S d M weight ε z (fun l => (A.test i).path.referenceLog (F.freeNode l) t)
              (Blueprint.complexify v)

/-- The real square is read at one order in one neighbourhood at the far columns of all tuned families.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
def PointReadsIn (S : CoreSquare P) (N : Set (Space (n + q))) (d jets : ℕ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∃ M : ℝ, 0 < M ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
        FreeRay S.context (A.test i).path lower → far.Ready (A.test i).path t →
        ∀ v ∈ N, ∀ z : Space ((n + k) + q),
          squareRealProjection n k q z = Fin.append v (pathFreePoint (A.test i).path t) →
          SquareRealRead S d M weight ε z (fun l => (A.test i).path.referenceLog (F.freeNode l) t)
            (Blueprint.complexify v)

/-- The base request of the real square demands. -/
def squareBase (m n q k : ℕ) (c : Space (n + q)) : PacketRequest m (n + q) k c :=
  { (ExactZeroCharts.packet_request_nonempty m (n + q) k c).some with ordinaryDomainRequirements := [] }

theorem squareBase_germ (m n q k : ℕ) (c : Space (n + q)) (d : ℕ) :
    OrdinaryRequirementsAtGerm (squareRealJetDemand (squareBase m n q k c) d) :=
  fun _ hU => absurd hU List.not_mem_nil

/-- The far reads of one scalar at one request in one neighbourhood with one bound.
Source: `04-calculus.tex:46–77,197–241,494–605,675–687`. -/
def FarReadsIn {dim : ℕ} {c : Space dim} (D : PacketCore Tag F dim c) (K : PacketAtlas Tag F dim c)
    (R : PacketRequest m dim k c) (N : Set (Space dim)) (M : ℝ) : Prop :=
  ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ sign,
    ∃ r : RepresentativeAt (K.raw sign (PacketLabel.root m)) (D.realLift (Fin.append v p))
      (Blueprint.complexify (Fin.append v p)), FarRead K R M weight ε sign _ v p r

/-- The far reads of the scalars of a square at the demand of one order give the estimates of the real square of that
order over the intersection of their neighbourhoods. Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem regionRead_at (S : CoreSquare P) {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ S.context.freeDomain)
    (d : ℕ) (N : Fin q → Set (Space (n + q))) (M : Fin q → ℝ) (positive : ∀ c, 0 < M c)
    (small : ∀ c, FarReadsIn S.context (S.core c).toPacketAtlas
      (squareRealJetDemand (squareBase m n q k (Fin.append b u)) d) (N c) (M c)) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      ∀ v ∈ S.context.ordinaryDomain ∩ ⋂ c, (N c ∩ (S.core c).ordinaryDomain), ∀ p ∈ farFree F T,
        ∀ z : Space ((n + k) + q), squareRealProjection n k q z = Fin.append v p →
          SquareRealRead S d bound weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v) := by
  classical
  let base : PacketRequest m (n + q) k (Fin.append b u) := squareBase m n q k (Fin.append b u)
  let R := squareRealJetDemand base d
  let bound := 1 + ∑ c, M c
  have boundLe (c : Fin q) : M c ≤ bound := by
    have h := Finset.single_le_sum (f := M) (fun c _ => (positive c).le) (Finset.mem_univ c)
    dsimp only [bound]
    linarith
  have boundPositive : 0 < bound := by
    have : 0 ≤ ∑ c, M c := Finset.sum_nonneg fun c _ => (positive c).le
    dsimp only [bound]
    linarith
  refine ⟨bound, boundPositive, fun weight ε hε => ?_⟩
  choose T low read using fun c : Fin q => small c weight ε hε
  let level := T₀ + ∑ c, T c
  have levelNonneg : 0 ≤ level := add_nonneg nonneg (Finset.sum_nonneg fun c _ => low c)
  refine ⟨level, levelNonneg, fun v hv p hp z projection => ?_⟩
  have far₀ : p ∈ farFree F T₀ := farFree_mono F nonneg
    (le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => low c)) hp
  have farOf (c : Fin q) : p ∈ farFree F (T c) := farFree_mono F (low c)
    ((Finset.single_le_sum (f := T) (fun c _ => low c) (Finset.mem_univ c)).trans (le_add_of_nonneg_left nonneg)) hp
  have room : z ∈ squareRealDomain S := by
    change squareRealProjection n k q z ∈ S.context.realDomain ∩ ⋂ c, (S.core c).realDomain
    rw [projection]
    refine ⟨(S.context.real_domain_product _).mpr ⟨?_, ?_⟩, mem_iInter.mpr fun c =>
      ((S.core c).real_domain_product _).mpr ⟨?_, ?_⟩⟩
    · simpa only [Fin.append_left] using hv.1
    · simpa only [Fin.append_right] using wide far₀
    · simpa only [Fin.append_left] using (mem_iInter.mp hv.2 c).2
    · have own := wide far₀
      rw [← S.free_domain c] at own
      simpa only [Fin.append_right] using own
  choose r good using fun c : Fin q => read c v (mem_iInter.mp hv.2 c).1 p (farOf c) true
  have point : complexifyLinear ((n + q) + k) (squareRealProjection n k q z) = Blueprint.complexify (Fin.append v p) := by
    rw [projection, complexifyLinear_apply]
  -- the real derivatives are the jets of the root raw
  have jet (c : Fin q) {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
      (iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) c : ℂ) =
        complexIndependentJet (squareRealRawWord word)
          (((S.core c).raw true (PacketLabel.root m)).value (r c).representative)
          (Blueprint.complexify (Fin.append v p)) := by
    have own : squareRealProjection n k q z ∈ (S.core c).realDomain := mem_iInter.mp room.2 c
    let s := (S.core c).realCentral _ own
    have here : complexifyLinear ((n + q) + k) (squareRealProjection n k q z) ∈
        (S.core c).central.domain s.representative := by
      rw [complexifyLinear_apply]
      exact s.contains
    have h := squareRealEquation_frameJet S room c ⟨s.representative, here, s.same_lift⟩ word
    rw [h]
    have tag : ((S.core c).raw true (PacketLabel.root m)).tag (r c).representative =
        (S.core c).realLift (squareRealProjection n k q z) := by
      rw [(r c).same_lift, S.lift c, projection]
    have germ : (S.core c).central.value s.representative =ᶠ[𝓝 (Blueprint.complexify (Fin.append v p))]
        ((S.core c).raw true (PacketLabel.root m)).value (r c).representative := by
      have there : Blueprint.complexify (Fin.append v p) ∈ (S.core c).central.domain s.representative := by
        rw [← point]; exact here
      filter_upwards [((S.core c).raw true (PacketLabel.root m)).domain_open _ |>.mem_nhds (r c).contains,
        ((S.core c).central.domain_open _).mem_nhds there] with y h₁ h₂
      exact ((S.core c).root_identity true _ y ⟨(r c).representative, h₁, tag⟩ ⟨s.representative, h₂, s.same_lift⟩).symm
    change complexIndependentJet _ ((S.core c).central.value s.representative) _ = _
    rw [point]
    exact (complexIndependentJet_eventuallyEq germ _).self_of_nhds
  have jetNorm (c : Fin q) {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
      ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) c‖ =
        ‖complexIndependentJet (squareRealRawWord word)
          (((S.core c).raw true (PacketLabel.root m)).value (r c).representative)
          (Blueprint.complexify (Fin.append v p))‖ := by
    rw [← jet c word, Complex.norm_real]
  have words {a : ℕ} (low : a ≤ d) (word : Fin a → Fin ((n + k) + q)) : squareRealRawWord word ∈ R.derivatives :=
    squareRealJetDemand_mem base low word
  refine ⟨room, fun c => ?_, fun a low word ordinary => ?_, fun a low word l uses first => ?_⟩
  · have none : squareRealRawWord (n := n) (k := k) (q := q) (Fin.elim0 : Fin 0 → Fin ((n + k) + q)) = [] := by
      simp [squareRealRawWord]
    have h := (good c).close [] (none ▸ words (Nat.zero_le d) Fin.elim0) (fun _ h => absurd h List.not_mem_nil)
    have value := jet c (Fin.elim0 : Fin 0 → Fin ((n + k) + q))
    rw [iteratedFDeriv_zero_apply, none] at value
    rw [← value] at h
    have ordinaryPart : (fun j : Fin (n + q) => Blueprint.complexify (Fin.append v p) (Fin.castAdd k j)) =
        Blueprint.complexify v := by
      funext j
      simp only [Blueprint.complexify, Fin.append_left]
    change ‖(S.equation z c : ℂ) - ((S.core c).coefficient true 0).value (fun j =>
      Blueprint.complexify (Fin.append v p) (Fin.castAdd k j))‖ ≤ ε at h
    rwa [ordinaryPart, S.coefficient_eq c] at h
  · refine (pi_norm_le_iff_of_nonneg boundPositive.le).mpr fun c => ?_
    rw [jetNorm c word]
    exact ((good c).ordinary _ (words low word) (squareRealRawWord_ordinary ordinary)).trans (boundLe c)
  · have pos := Real.exp_pos (weight * Real.log (p l))
    have each (c : Fin q) :
        ‖iteratedFDeriv ℝ a S.equation z (fun j => (realFrame ((n + k) + q)).vec (word j)) c‖ ≤
          ε / Real.exp (weight * Real.log (p l)) := by
      rw [le_div_iff₀ pos, jetNorm c word, mul_comm]
      exact (good c).free _ (words low word) l (squareRealRawWord_earliest (F := F) l uses first)
    have total := (pi_norm_le_iff_of_nonneg (div_nonneg hε.le pos.le)).mpr each
    rw [le_div_iff₀ pos] at total
    rwa [mul_comm] at total

/-- The atlases of the packets give the estimates of the real square over whole far regions.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem regionReads (S : CoreSquare P) {T₀ : ℝ} (nonneg : 0 ≤ T₀) (wide : farFree F T₀ ⊆ S.context.freeDomain)
    (reads : ∀ c, AtlasFarReads S.context (S.core c).toPacketAtlas) : S.RegionReads := by
  classical
  intro d
  choose N M opened inside positive small using fun c : Fin q =>
    reads c (squareRealJetDemand (squareBase m n q k (Fin.append b u)) d) (squareBase_germ m n q k _ d)
  obtain ⟨bound, boundPositive, rest⟩ := regionRead_at S nonneg wide d N M positive small
  exact ⟨_, bound, S.context.ordinaryDomain_open.inter (isOpen_iInter_of_finite fun c =>
    (opened c).inter (S.core c).ordinaryDomain_open), ⟨S.context.ordinary_contains, mem_iInter.mpr fun c =>
      ⟨inside c, (S.core c).ordinary_contains⟩⟩, boundPositive, rest⟩

/-- The far columns of tuned families lie in the far regions, so a read over a far region is a read at them.
Source: `04-calculus.tex:46–77`. -/
theorem pointReadsIn_of {S : CoreSquare P} (anchors : PacketRegimeWitness C₀) {d : ℕ} {N : Set (Space (n + q))}
    {M : ℝ} (positive : 0 < M)
    (small : ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S d M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v)) :
    S.PointReadsIn N d 0 := by
  refine fun {n₁ b₁ R₁ ι} A _ _ tuned => ⟨M, positive, fun weight ε hε => ?_⟩
  obtain ⟨T, nonneg, read⟩ := small weight ε hε
  obtain ⟨far, common, region⟩ := controlledFamily_farFree anchors.flag_saturated A tuned nonneg
  refine ⟨far, common, fun i lower t before cut _ ready v hv z projection => ?_⟩
  have past : (A.test i).workingAnchor - R₁.backstep < t := cut.trans_lt before
  have begun : (A.test i).path.start < t := (A.test i).path_backstep.trans_lt past
  have h := read v hv _ (region i t past ready) z projection
  have logs : (fun l => Real.log (pathFreePoint (A.test i).path t l)) =
      fun l => (A.test i).path.referenceLog (F.freeNode l) t := by
    funext l
    rw [pathFreePoint_eq _ begun, Real.log_exp]
  rwa [logs] at h

/-- The far columns of tuned families lie in the far regions. Source: `04-calculus.tex:46–77`. -/
theorem RegionReads.points {S : CoreSquare P} (reads : S.RegionReads) (anchors : PacketRegimeWitness C₀) :
    S.PointReads := by
  intro d
  obtain ⟨N, M, opened, inside, positive, small⟩ := reads d
  exact ⟨N, 0, opened, inside, pointReadsIn_of anchors positive small⟩

#print axioms regionRead_at
#print axioms regionReads
#print axioms pointReadsIn_of
#print axioms RegionReads.points

end Hilbert16.CleanRoom.CoreSquare
