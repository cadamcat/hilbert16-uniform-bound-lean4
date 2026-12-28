import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.Retest.FormalArray
/-! # The real branch of a square with derivatives of every order in one room

The real branch is near the limiting root at all far points with ordinary part near the ordinary point: the equations
are near their limiting coefficients there, which vanish at the root, and the regular linearization pays the distance.
So one product of an ordinary neighbourhood and a far region holds the graph in the one neighbourhood where the real
square is read at every order, and there the branch has the derivatives of a packet of every order. The regularity
of the linearization fixes the room; a higher order changes only the bound and the far threshold.
Source: `04-calculus.tex:46–77,540–605,675–687,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The real branch is near the limiting root at the far points with ordinary part near the ordinary point, as soon
as the real square is read at order zero near the root. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem branch_close (S : CoreSquare P) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    {N : Set (Space (n + q))} {M : ℝ} (opened : IsOpen N) (inside : Fin.append b u ∈ N)
    (read : ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ v ∈ N, ∀ p ∈ farFree F T, ∀ z : Space ((n + k) + q),
      squareRealProjection n k q z = Fin.append v p →
        SquareRealRead S 0 M weight ε z (fun l => Real.log (p l)) (Blueprint.complexify v))
    {ρ : ℝ} (radius : 0 < ρ) :
    ∃ σ T : ℝ, 0 < σ ∧ 0 ≤ T ∧ ∀ c : Space n, ‖c - b‖ < σ → ∀ p ∈ farFree F T,
      Fin.append c p ∈ room.problem.sourceDomain → ‖B.value (Fin.append c p) - u‖ < ρ := by
  classical
  let size := ‖room.problem.linearization.symm.toContinuousLinearMap‖
  have sized : 0 ≤ size := norm_nonneg _
  obtain ⟨σ, σPositive, σFit⟩ := Metric.isOpen_iff.mp opened _ inside
  let ε := ρ / (8 * (size + 1))
  have εPositive : 0 < ε := by positivity
  obtain ⟨τ, τPositive, τFit⟩ := Metric.eventually_nhds_iff_ball.mp (leadingCoefficient_small P εPositive)
  obtain ⟨T, T0, reads⟩ := read 0 ε εPositive
  refine ⟨min σ τ, T, lt_min σPositive τPositive, T0, fun c hc p hp source => ?_⟩
  let y : Space (n + k) := Fin.append c p
  have ordinaryPart : packetOrdinaryInput y = c := by
    funext j; simp only [y, packetOrdinaryInput, Fin.append_left]
  have freePart : packetFreeInput y = p := by
    funext j; simp only [y, packetFreeInput, Fin.append_right]
  have projected (x : Space q) : squareRealProjection n k q (Fin.append y x) = Fin.append (Fin.append c x) p := by
    rw [squareRealProjection_append, realOrdinaryGraphInput, ordinaryPart, freePart]
  have joined {x : Space q} {s : ℝ} (positive : 0 < s) (left : ‖c - b‖ < s) (right : ‖x - u‖ < s) :
      Fin.append c x ∈ ball (Fin.append b u) s := by
    refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff positive).mpr fun j => ?_)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Pi.sub_apply, Fin.append_left] using (norm_le_pi_norm _ l).trans_lt left
    · simpa only [Pi.sub_apply, Fin.append_right] using (norm_le_pi_norm _ l).trans_lt right
  have closeσ : ‖c - b‖ < σ := hc.trans_le (min_le_left _ _)
  have closeτ : ‖c - b‖ < τ := hc.trans_le (min_le_right _ _)
  have limit := reads (Fin.append c u) (σFit (joined σPositive closeσ (by rwa [sub_self, norm_zero]))) p hp
    (Fin.append y u) (projected u)
  have residual : ‖room.problem.equation (Fin.append y u)‖ ≤ 2 * ε := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    rw [room.actual_equation]
    have value := limit.value e
    have leading := τFit _ (joined τPositive closeτ (by rwa [sub_self, norm_zero])) e
    have triangle := norm_add_le ((S.equation (Fin.append y u) e : ℂ) -
      ((P.equation e).coefficient true 0).value (Blueprint.complexify (Fin.append c u)))
      (((P.equation e).coefficient true 0).value (Blueprint.complexify (Fin.append c u)))
    rw [sub_add_cancel, Complex.norm_real] at triangle
    linarith
  have h := B.correction y source
  rw [room.root_eq] at h
  have operator := room.problem.linearization.symm.toContinuousLinearMap.le_opNorm
    (room.problem.equation (Fin.append y u))
  change ‖room.problem.linearization.symm (room.problem.equation (Fin.append y u))‖ ≤
    size * ‖room.problem.equation (Fin.append y u)‖ at operator
  have product : size * ‖room.problem.equation (Fin.append y u)‖ ≤ (size + 1) * (2 * ε) :=
    mul_le_mul (by linarith) residual (norm_nonneg _) (by positivity)
  have value : (size + 1) * (2 * ε) = ρ / 4 := by
    dsimp only [ε]
    field_simp
    ring
  linarith

/-- The real branch of a square read in one room up to each order has, for each bound of the orders, the derivatives
of a packet of every order up to the bound over one product of an ordinary neighbourhood and a far region; only the
bound and the far threshold depend on the order.
Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem branchFarJets_oneRoom (S : CoreSquare P) {A : FlagSequence F} (sat : Saturated A) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (reads : S.OneRoomReads) {V₀ : Set (Space n)} (openV₀ : IsOpen V₀)
    (inV₀ : b ∈ V₀) {T₀ : ℝ} (nonneg : 0 ≤ T₀)
    (source : productSet V₀ (farFree F T₀) ⊆ room.problem.sourceDomain) :
    ∀ top : ℕ, ∃ (V : Set (Space n)) (T₁ : ℝ), IsOpen V ∧ b ∈ V ∧ V ⊆ V₀ ∧ T₀ ≤ T₁ ∧ ∀ d ≤ top, ∃ K : ℝ, 0 < K ∧
      ∀ weight ε : ℝ, 0 < ε → ∃ T : ℝ, T₁ ≤ T ∧ ∀ c ∈ V, ∀ p ∈ farFree F T,
        FarJets B.value d K weight ε (Fin.append c p) p := by
  classical
  intro top
  obtain ⟨N, opened, inside, every⟩ := reads top
  obtain ⟨σN, σNPositive, σNFit⟩ := Metric.isOpen_iff.mp opened _ inside
  obtain ⟨M₀, -, read₀⟩ := every 0 (Nat.zero_le _)
  obtain ⟨σ, T, σPositive, T0, close⟩ := branch_close S room B opened inside read₀ (half_pos σNPositive)
  let V := V₀ ∩ ball b (min σ (σN / 2))
  have openV : IsOpen V := openV₀.inter isOpen_ball
  have bV : b ∈ V := ⟨inV₀, mem_ball_self (lt_min σPositive (half_pos σNPositive))⟩
  let T₁ := max T₀ T
  have T₁0 : 0 ≤ T₁ := nonneg.trans (le_max_left _ _)
  have farT₀ : farFree F T₁ ⊆ farFree F T₀ := farFree_mono F nonneg (le_max_left _ _)
  have farT : farFree F T₁ ⊆ farFree F T := farFree_mono F T0 (le_max_right _ _)
  have sourceV : productSet V (farFree F T₁) ⊆ room.problem.sourceDomain :=
    fun y hy => source ⟨hy.1.1, farT₀ hy.2⟩
  have split (y : Space (n + k)) : y = Fin.append (packetOrdinaryInput y) (packetFreeInput y) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [packetOrdinaryInput, Fin.append_left]
    · simp only [packetFreeInput, Fin.append_right]
  have near : ∀ y ∈ productSet V (farFree F T₁),
      Fin.append (fun j => y (Fin.castAdd k j)) (B.value y) ∈ N := by
    intro y hy
    have ordinary : ‖packetOrdinaryInput y - b‖ < min σ (σN / 2) := mem_ball_iff_norm.mp hy.1.2
    have distance := close (packetOrdinaryInput y) (ordinary.trans_le (min_le_left _ _)) (packetFreeInput y)
      (farT hy.2) (by rw [← split y]; exact sourceV hy)
    rw [← split y] at distance
    refine σNFit (mem_ball_iff_norm.mpr ((pi_norm_lt_iff σNPositive).mpr fun j => ?_))
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have h := (norm_le_pi_norm (packetOrdinaryInput y - b) l).trans_lt (ordinary.trans_le (min_le_right _ _))
      simp only [Pi.sub_apply, Fin.append_left]
      simp only [Pi.sub_apply, packetOrdinaryInput] at h
      linarith
    · have h := (norm_le_pi_norm (B.value y - u) l).trans_lt distance
      simp only [Pi.sub_apply, Fin.append_right]
      simp only [Pi.sub_apply] at h
      linarith
  refine ⟨V, T₁, openV, bV, inter_subset_left, le_max_left _ _, fun d le => ?_⟩
  obtain ⟨M, positive, read⟩ := every d le
  exact S.branchFarJets_on sat room B positive read openV T₁0 near sourceV

/-- The far columns of tuned families are read, for each bound of the orders, in one neighbourhood at every order up to
the bound. Source: `04-calculus.tex:46–77`. -/
theorem OneRoomReads.points {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀} {S : CoreSquare P}
    (reads : S.OneRoomReads) (anchors : PacketRegimeWitness C₀) (top : ℕ) :
    ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧ ∀ d ≤ top, S.PointReadsIn N d 0 := by
  obtain ⟨N, opened, inside, every⟩ := reads top
  refine ⟨N, opened, inside, fun d le => ?_⟩
  obtain ⟨M, positive, small⟩ := every d le
  exact pointReadsIn_of anchors positive small

/-- A solved chart over a square read in one room up to each order has, for each bound of the orders, slow real
backgrounds of every order up to the bound in one neighbourhood, when the old chart has them in one neighbourhood.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem slowBackgrounds_oneRoom {T₀ Lift : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
    (S : CoreSquare P) (reads : S.OneRoomReads) {near₂ : Set (ComplexSpace (n + q))}
    (room₂ : RealNeighbourhood S.context near₂) (slowly : ∀ J, JointGrowth.SlowBackgroundsIn S.context near₂ J)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom S) (B : RealOrdinaryBranch room.problem)
    (Z : PacketCore Lift F n b) (source : Z.realDomain ⊆ room.problem.sourceDomain)
    (freeInside : Z.freeDomain ⊆ S.context.freeDomain)
    (backgrounds : ∀ x ∈ Z.realDomain, Z.realBackgroundFunction x =
      S.context.realBackgroundFunction (realOrdinaryGraphInput x (B.value x))) :
    ∀ top : ℕ, ∃ near : Set (ComplexSpace n), RealNeighbourhood Z near ∧
      ∀ J ≤ top, JointGrowth.SlowBackgroundsIn Z near J := by
  classical
  intro top
  obtain ⟨N, opened, inside, points⟩ := reads.points anchors top
  obtain ⟨box₂, N₂, compact₂, fit₂, openN, inN, strips⟩ :=
    exists_jetStrips (Fin.append b u) room₂.opened room₂.contains
  obtain ⟨ρ, radius, ρFit⟩ := Metric.isOpen_iff.mp openN _ inN
  obtain ⟨κ₀, κPositive, all⟩ := branchRayJets_at S anchors room B opened inside radius
  have own := realPart_neighbourhood Z.ordinaryDomain_open Z.ordinary_contains
  let near := ball (Blueprint.complexify b) κ₀ ∩
    (ball (Blueprint.complexify b) ρ ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ Z.ordinaryDomain})
  have nearRoom : RealNeighbourhood Z near := ⟨isOpen_ball.inter (isOpen_ball.inter own.1),
    ⟨mem_ball_self κPositive, mem_ball_self radius, own.2.1⟩, fun x hx => own.2.2 x hx.2.2⟩
  exact ⟨near, nearRoom, fun J le => slowBackground_at S room B Z source freeInside backgrounds J (slowly J) compact₂
    fit₂ strips radius ρFit (all J 0 (points J le)) nearRoom inter_subset_left fun _ hx => hx.2.1⟩

#print axioms branch_close
#print axioms OneRoomReads.points
#print axioms slowBackgrounds_oneRoom
#print axioms branchFarJets_oneRoom

end Hilbert16.CleanRoom.CoreSquare
