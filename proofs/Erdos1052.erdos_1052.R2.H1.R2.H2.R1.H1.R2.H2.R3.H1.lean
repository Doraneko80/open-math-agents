import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3
-- Credit: @Doraneko80
-- q^r = -1 (mod p) iff the multiplicative order of q mod p divides 2r but not r,
-- for an odd prime p. Verified against Mathlib at the pinned commit.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro p q r hp hp2

  haveI : Fact p.Prime := ⟨hp⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have h3 : (-1 : ZMod p) + 1 = 1 + 1 := by rw [h]
      have h4 : (-1 : ZMod p) + 1 = 0 := by ring
      rw [h4] at h3
      rw [show (2 : ZMod p) = 1 + 1 by ring]
      exact h3.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hpp : p = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
      · exact absurd h1 hp.ne_one
      · exact h1
    exact hp2 hpp
  constructor
  · intro hdvd
    have h0 : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdvd
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
      exact h
    have hxr : (q : ZMod p) ^ r = -1 := by
      rw [add_comm] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h2r : (q : ZMod p) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hxr]; ring
    have hdvd2 : orderOf (q : ZMod p) ∣ 2 * r := orderOf_dvd_iff_pow_eq_one.mpr h2r
    have hord : orderOf (q : ZMod p) ≠ 0 := by
      intro h0'
      rw [h0'] at hdvd2
      have hzero : 2 * r = 0 := Nat.eq_zero_of_zero_dvd hdvd2
      rcases Nat.mul_eq_zero.mp hzero with h2' | hr
      · exact absurd h2' (by norm_num)
      · subst hr
        simp only [pow_zero] at hxr
        exact hne hxr.symm
    refine ⟨hord, hdvd2, ?_⟩
    intro hdr
    have h1 : (q : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdr
    exact hne (hxr.symm.trans h1)
  · rintro ⟨hord, hdvd2, hndvd⟩
    have h2r : (q : ZMod p) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd2
    have hsq : (q : ZMod p) ^ r * (q : ZMod p) ^ r = 1 := by
      rw [← pow_add, show r + r = 2 * r from by ring, h2r]
    have hfac : ((q : ZMod p) ^ r - 1) * ((q : ZMod p) ^ r + 1) = 0 := by
      have hh : ((q : ZMod p) ^ r - 1) * ((q : ZMod p) ^ r + 1)
          = (q : ZMod p) ^ r * (q : ZMod p) ^ r - 1 := by ring
      rw [hh, hsq]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso
      exact hndvd (orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp h))
    · have h1 : ((1 + q ^ r : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_comm]
        exact h
      exact (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mp h1
