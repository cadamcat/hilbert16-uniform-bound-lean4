import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.MemberEstimates
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Reads at the marks of the free paths, in the form the estimates of a solved member ask

The sheets read on the bands at some constants are read at larger ones, and the sheets served over the fringe for the scalar and for
every background, each far out from its own level, are served together beyond one level.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {W : PacketRequest m n k b} {ι : Type}

/-- The size of the bands grows with the constant. -/
theorem bandSize_mono (T : ControlledPacketTests F b W ι) {K K' : ℝ} (le : K ≤ K') {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) : bandSize T K i sign j z ≤ bandSize T K' i sign j z := by
  unfold bandSize
  have own := (ownSize_pos (T.test i) hz).le
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right le own) le)

/-- The mass of the bands grows with the constant and decreases with the precision. -/
theorem bandMass_mono (T : ControlledPacketTests F b W ι) {K K' p p' : ℝ} (le : K ≤ K') (K0 : 0 ≤ K') (hp : p' ≤ p) {i : ι}
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    K * defectSize ((T.test i).geometry.determination sign j) j p z ≤ bandMass T K' p' i sign j z :=
  mul_le_mul le (defectSize_anti hz hp) (defectSize_nonneg _ _ _ _) K0

/-- Bands read at some constants are read at larger ones, at a stronger threshold and with fewer items and derivatives. -/
theorem BandsRead.mono {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {T : ControlledPacketTests F b W ι}
    {mark : ι → Bool → Fin m → G.Lift} {t t' : Finset (OldItem m q)} {N N' : ℕ} {H H' : RateThreshold m} {c C C' : ℝ}
    {size size' mass mass' : ι → Bool → Fin m → ℂ → ℝ} (h : BandsRead A₀ clean T mark t N H c C size mass) (sub : t' ⊆ t) (le : N' ≤ N)
    (weaker : ∀ i x, H'.Ready (T.test i).path x → H.Ready (T.test i).path x) (hC : C ≤ C')
    (hs : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).belowSide → size i sign j z ≤ size' i sign j z)
    (hm : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).belowSide → mass i sign j z ≤ mass' i sign j z) :
    BandsRead A₀ clean T mark t' N' H' c C' size' mass' := fun i sign j z below ready =>
  (h i sign j z below (weaker i _ ready)).mono sub le hC (hs i sign j z below) (hm i sign j z below)

/-- Sheets served over the fringe of a band for the scalar and for every background, each beyond its own level, are served together
beyond one level. Source: `04-calculus.tex:46–77,95–109,943–1004`. -/
theorem exists_fringeServed {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {A : ControlledPacketTests F b W ι}
    {pmark : ι → Bool → Fin m → G.Lift} {last : ι → Bool → G.Lift} {H : RateThreshold m} {gain c : ℝ} {D : Finset (Demand m n k q)}
    {sign : Bool} {j : Fin m}
    (main : ∃ L, ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
      ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c D sign j (pmark i sign j) (nextMark (pmark i) (last i) sign j)
        ((A.test i).input z))
    (back : ∀ l, ∃ L, ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
      ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c D sign j (pmark i sign j) (nextMark (pmark i) (last i) sign j)
        ((A.test i).input z)) :
    ∃ L, FringeServed C clean A pmark last ⟨H.comparisons ++ (farThreshold m L).comparisons⟩ gain c D sign j := by
  obtain ⟨L₀, main⟩ := main
  choose L back using back
  let L' : ℝ := |L₀| + ∑ l, |L l|
  have le₀ : L₀ ≤ L' := (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => abs_nonneg _))
  have le (l : Fin m) : L l ≤ L' := (le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |L l|) (fun l _ => abs_nonneg _)
    (Finset.mem_univ l)).trans (le_add_of_nonneg_left (abs_nonneg _)))
  refine ⟨L', fun i z hz ready => ?_⟩
  obtain ⟨readyH, readyL⟩ := (RateThreshold.ready_append H (farThreshold m L')).mp ready
  have far := farThreshold_ready readyL
  exact ⟨main i z hz readyH (far.mono le₀), fun l => back l i z hz readyH (far.mono (le l))⟩

#print axioms BandsRead.mono
#print axioms exists_fringeServed

end Hilbert16.CleanRoom.Series
