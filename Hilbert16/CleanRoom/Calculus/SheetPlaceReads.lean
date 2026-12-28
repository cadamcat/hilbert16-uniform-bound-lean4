import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphInputJetBound
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The sheets above the real ray are read

Through every far point of a sheet above the real ray runs one of the served old trials. The old raw functions which the old answers
pay along these trials are bounded there with their defects. The logarithms at the point are those of the new family, so the bounds
hold in the sizes of the new bands. The defects of the equations are small, so the Jacobian is bounded below, and the sheet is read.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-! ### Small defects -/

/-- Far out the defects of all bands of a family are small. Source: `03-separation.tex:149–205`; `04-calculus.tex:110–127`. -/
theorem exists_defects_small {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ W.taylorOrder) {p δ : ℝ} (p0 : 0 < p) (δ0 : 0 < δ) :
    ∃ L, ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      defectSize ((A.test i).geometry.determination sign j) j p z ≤ δ := by
  obtain ⟨L₀, loss⟩ := exists_reference_loss A rooms order one_pos
  let c : ℝ := Fintype.card (Fin m × Option (Fin m)) + 1
  have c0 : 0 < c := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, Real.exp (-p * M) ≤ δ / c := by
    refine ⟨-(Real.log (δ / c)) / p, ?_⟩
    have e : -p * (-(Real.log (δ / c)) / p) = Real.log (δ / c) := by field_simp
    rw [e, Real.exp_log (div_pos δ0 c0)]
  refine ⟨max L₀ (M + 2), fun i sign j z hz far => ?_⟩
  have each : ∀ x ∈ admissible F j, Real.exp (-p * cutoffCost ((A.test i).geometry.determination sign j) x.1 x.2 z) ≤ δ / c := fun x hx => by
    have ref := loss i sign j x.1 x.2 z (mem_admissible.mp hx) hz (far.mono (le_max_left _ _)) j le_rfl
    have big := (far.mono (le_max_right _ _)).log j
    refine (Real.exp_le_exp.mpr ?_).trans hM
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ c0, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ δ0.le
  have : ((admissible F j).card : ℝ) ≤ Fintype.card (Fin m × Option (Fin m)) := by exact_mod_cast Finset.card_le_univ _
  linarith

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-! ### The old labels of some items -/

section Labels

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

open Classical in
/-- The labels below the last depth at which the raw functions among some items are read, for one source.
Source: `03-separation.tex:91–112`; `04-calculus.tex:1018–1049,1086–1105`. -/
def itemLabels (t : Finset (OldItem m q)) (a : Source m q) : Finset (Bool × PacketLabel m) :=
  (rawLabels t).biUnion fun x => if x.1 = a then
    ((Finset.univ : Finset (Bool × Fin m)).filter fun y => Source.At y.2.val a ∧ x.2 ∈ readLabels symbols A clean y.1 a y.2.val).image
      fun y => (y.1, ⟨y.2.castSucc, prefixOf y.2.castSucc x.2⟩) else ∅

variable {symbols A clean}

theorem mem_itemLabels {t : Finset (OldItem m q)} {a : Source m q} {ν : FlagExponent m} (h : .raw a ν ∈ t) {sign : Bool} {j : Fin m}
    (at' : Source.At j.val a) (hν : ν ∈ readLabels symbols A clean sign a j.val) :
    (sign, (⟨j.castSucc, prefixOf j.castSucc ν⟩ : PacketLabel m)) ∈ itemLabels symbols A clean t a := by
  classical
  refine Finset.mem_biUnion.mpr ⟨(a, ν), mem_rawLabels h, ?_⟩
  rw [ite_eq_left rfl]
  exact Finset.mem_image.mpr ⟨(sign, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, at', hν⟩, rfl⟩

variable (symbols A clean) in
/-- The raw functions of the old sources among some items, at all points of a family below the sides and off the earlier collars.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127`. -/
def SourcesPaid {O : PacketRequest m (n + q) k (Fin.append b u)} {ι : Type}
    (T : ControlledPacketTests F (Fin.append b u) O ι) (mark : ι → Bool → Fin m → Tag) (t : Finset (OldItem m q)) (d : ℕ)
    (H : RateThreshold m) (κ K p : ℝ) : Prop :=
  ∀ a, RawsPaid T mark (sourceAtlas symbols A a) (itemLabels symbols A clean t a) d H κ K p

end Labels

/-! ### Jets of the input over a sheet -/

/-- The first derivatives of the input over a sheet are bounded with the sheet. Source: `04-calculus.tex:943–960`. -/
theorem sheet_input_jets {sign : Bool} {p : Fin (m + 1)} {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign p) L y) {N : ℕ} {C : ℝ}
    (jets : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → ‖complexVectorJet w ((G.atDepth sign p).value s.representative) y‖ ≤ C)
    (l : Fin ((n + q) + k)) (sl : ComplexDerivativeSlot (n + k)) (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ N) :
    ‖complexIndependentJet w (slotD sl fun y => (G.atDepth sign p).graphInput s.representative y l) y‖ ≤ max 1 C := by
  rw [← jet_concat]
  have long : (w ++ [sl]).length ≤ N + 1 := by simpa using hw
  exact (norm_le_pi_norm (complexVectorJet (w ++ [sl]) ((G.atDepth sign p).graphInput s.representative) y) l).trans
    (graphInput_jet_bound _ _ _ (by simp) y (jets _ long))

/-! ### The logarithms over a sheet -/

section Seeds

variable {K : PacketCore G.Lift F n b} {W : PacketRequest m n k b} {T : PacketTest F n b W} (seed : PacketFlagEvaluation K T)
  (logs : ∀ sign j l, K.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))

include logs in
/-- An evaluated new test has a sheet at every point of its rooms, at the determination of the band. -/
theorem exists_seed_sheet {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    Nonempty (VectorRepresentativeAt (G.atDepth sign j.castSucc) (seed.lift sign j) (T.input z)) := by
  obtain ⟨r⟩ := exists_representative (seed.logarithm sign j j) hz
  rw [seed.logarithm_lift] at r
  revert r
  rw [logs]
  exact fun r => ⟨⟨r.representative.graph, r.contains.1, r.same_lift⟩⟩

include logs in
/-- The old logarithms over a sheet at the determination of an evaluated test are its logarithms.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,223–241`. -/
theorem logarithm_on_sheet {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) (seed.lift sign j) (T.input z)) (l : Fin m) :
    ∃ f : RepresentativeAt (S.context.logarithm sign j l) (G.erase (seed.lift sign j))
      ((G.atDepth sign j.castSucc).graphInput s.representative (T.input z)), f.value = (T.geometry.determination sign j).logarithm l z := by
  obtain ⟨r⟩ := exists_representative (seed.logarithm sign j l) hz
  have value := (evaluation_jet (seed.logarithm sign j l) hz r []).symm.trans (seed.logarithm_identity sign j l z hz)
  have lift := seed.logarithm_lift sign j l
  revert r
  generalize (seed.logarithm sign j l).lift = L at lift ⊢
  subst lift
  rw [logs]
  intro r value
  have same := graphInput_germ (r.same_lift.trans s.same_lift.symm) r.contains.1 s.contains
  have dom : (G.atDepth sign j.castSucc).graphInput s.representative (T.input z) ∈
      (S.context.logarithm sign j l).domain r.representative.scalar := by
    rw [← same.eq_of_nhds]
    exact r.contains.2
  refine ⟨⟨r.representative.scalar, dom, r.representative.same_lift.trans (congrArg G.erase r.same_lift)⟩, ?_⟩
  refine Eq.trans ?_ value
  change (S.context.logarithm sign j l).value r.representative.scalar _ = (S.context.logarithm sign j l).value r.representative.scalar
    ((G.atDepth sign j.castSucc).graphInput r.representative.graph (T.input z))
  rw [same.eq_of_nhds]

include logs in
/-- The old logarithms over a sheet at another determination, where the logarithms of the scalar have at the point the germs of the
determination of the evaluated test, are its logarithms. Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,223–241,998–1004`. -/
theorem logarithm_on_sheet_at {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {L : G.Lift} (l : Fin m)
    (germ : SameGermAt (K.logarithm sign j l) (seed.lift sign j) L (T.input z))
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) L (T.input z)) :
    ∃ f : RepresentativeAt (S.context.logarithm sign j l) (G.erase L)
      ((G.atDepth sign j.castSucc).graphInput s.representative (T.input z)), f.value = (T.geometry.determination sign j).logarithm l z := by
  obtain ⟨r⟩ := exists_representative (seed.logarithm sign j l) hz
  have value := (evaluation_jet (seed.logarithm sign j l) hz r []).symm.trans (seed.logarithm_identity sign j l z hz)
  obtain ⟨r', near⟩ := germ ⟨r.representative, r.contains, r.same_lift.trans (seed.logarithm_lift sign j l)⟩
  have value' : (K.logarithm sign j l).value r'.representative (T.input z) = (T.geometry.determination sign j).logarithm l z :=
    near.eq_of_nhds.symm.trans value
  clear value near
  revert r' value'
  rw [logs]
  intro r value
  have same := graphInput_germ (r.same_lift.trans s.same_lift.symm) r.contains.1 s.contains
  have dom : (G.atDepth sign j.castSucc).graphInput s.representative (T.input z) ∈
      (S.context.logarithm sign j l).domain r.representative.scalar := by
    rw [← same.eq_of_nhds]
    exact r.contains.2
  refine ⟨⟨r.representative.scalar, dom, r.representative.same_lift.trans (congrArg G.erase r.same_lift)⟩, ?_⟩
  refine Eq.trans ?_ value
  change (S.context.logarithm sign j l).value r.representative.scalar _ = (S.context.logarithm sign j l).value r.representative.scalar
    ((G.atDepth sign j.castSucc).graphInput r.representative.graph (T.input z))
  rw [same.eq_of_nhds]

include logs in
/-- An evaluated new test has a sheet at another determination where the logarithm of its band has there the germs of the evaluation. -/
theorem exists_sheet_at {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {L : G.Lift}
    (germ : SameGermAt (K.logarithm sign j j) (seed.lift sign j) L (T.input z)) :
    Nonempty (VectorRepresentativeAt (G.atDepth sign j.castSucc) L (T.input z)) := by
  obtain ⟨r⟩ := exists_representative (seed.logarithm sign j j) hz
  obtain ⟨r', -⟩ := germ ⟨r.representative, r.contains, r.same_lift.trans (seed.logarithm_lift sign j j)⟩
  revert r'
  rw [logs]
  exact fun r => ⟨⟨r.representative.graph, r.contains.1, r.same_lift⟩⟩

end Seeds

#print axioms exists_defects_small
#print axioms sheet_input_jets
#print axioms logarithm_on_sheet
#print axioms logarithm_on_sheet_at

end Hilbert16.CleanRoom.Series
