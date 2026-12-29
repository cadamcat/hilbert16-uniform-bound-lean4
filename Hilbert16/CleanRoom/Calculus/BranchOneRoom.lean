import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.WideBranchJets
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.OneRoomReads
/-! # The real branch of a square with derivatives of every order in one room

The real branch is near the limiting root at all far points with ordinary part near the ordinary point: the equations
are near their limiting coefficients there, which vanish at the root, and the regular linearization pays the distance.
So one product of an ordinary neighbourhood and a far region holds the graph in the one neighbourhood where the real
square is read at every order, and there the branch has the derivatives of a packet of every order. The regularity
of the linearization fixes the room; a higher order changes only the bound and the far threshold.
Source: `04-calculus.tex:46–77,540–605,675–687,825–855`. -/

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

end Hilbert16.CleanRoom.CoreSquare
