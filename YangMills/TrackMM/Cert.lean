import YangMills.TrackMM.Tab

/-!
# Track MM (6): the kernel checks the table

One theorem for each part, so that the kernel frees its cache in between. No `native_decide`.
Written by `num/cert.py`.
-/

namespace YangMills.TrackMM

set_option maxRecDepth 100000

theorem tc0 : t0.all (rowchk tab) = true := by decide +kernel
theorem tc1 : t1.all (rowchk tab) = true := by decide +kernel
theorem tc2 : t2.all (rowchk tab) = true := by decide +kernel
theorem tc3 : t3.all (rowchk tab) = true := by decide +kernel
theorem tc4 : t4.all (rowchk tab) = true := by decide +kernel
theorem tc5 : t5.all (rowchk tab) = true := by decide +kernel
theorem tc6 : t6.all (rowchk tab) = true := by decide +kernel
theorem tc7 : t7.all (rowchk tab) = true := by decide +kernel
theorem tc8 : t8.all (rowchk tab) = true := by decide +kernel
theorem tc9 : t9.all (rowchk tab) = true := by decide +kernel
theorem tc10 : t10.all (rowchk tab) = true := by decide +kernel
theorem tc11 : t11.all (rowchk tab) = true := by decide +kernel
theorem tc12 : t12.all (rowchk tab) = true := by decide +kernel
theorem tc13 : t13.all (rowchk tab) = true := by decide +kernel
theorem tc14 : t14.all (rowchk tab) = true := by decide +kernel
theorem tc15 : t15.all (rowchk tab) = true := by decide +kernel
theorem tc16 : t16.all (rowchk tab) = true := by decide +kernel
theorem tc17 : t17.all (rowchk tab) = true := by decide +kernel
theorem tc18 : t18.all (rowchk tab) = true := by decide +kernel
theorem tc19 : t19.all (rowchk tab) = true := by decide +kernel
theorem tc20 : t20.all (rowchk tab) = true := by decide +kernel
theorem tc21 : t21.all (rowchk tab) = true := by decide +kernel
theorem tc22 : t22.all (rowchk tab) = true := by decide +kernel
theorem tc23 : t23.all (rowchk tab) = true := by decide +kernel
theorem tc24 : t24.all (rowchk tab) = true := by decide +kernel
theorem tc25 : t25.all (rowchk tab) = true := by decide +kernel
theorem tc26 : t26.all (rowchk tab) = true := by decide +kernel
theorem tc27 : t27.all (rowchk tab) = true := by decide +kernel
theorem tc28 : t28.all (rowchk tab) = true := by decide +kernel
theorem tc29 : t29.all (rowchk tab) = true := by decide +kernel
theorem tc30 : t30.all (rowchk tab) = true := by decide +kernel
theorem tc31 : t31.all (rowchk tab) = true := by decide +kernel
theorem tr0 : rowchk tab 474638 11564637638633066 = true := by decide +kernel
theorem tr1 : rowchk tab 510578 6498916958125822 = true := by decide +kernel
theorem tr2 : rowchk tab 506448 11840859871179916 = true := by decide +kernel
theorem tr3 : rowchk tab 569870 5876739401511682 = true := by decide +kernel
theorem tr4 : rowchk tab 607726 8235883347619065 = true := by decide +kernel
theorem tr5 : rowchk tab 574128 5496574663140002 = true := by decide +kernel
theorem tr6 : rowchk tab 540306 6498916958125822 = true := by decide +kernel
theorem tr7 : rowchk tab 1522191 8441028166609716 = true := by decide +kernel
theorem tr8 : rowchk tab 1560110 5962999525200142 = true := by decide +kernel
theorem tr9 : rowchk tab 1555886 5994404326394619 = true := by decide +kernel
theorem tr10 : rowchk tab 1621393 6498916958125822 = true := by decide +kernel
theorem tr11 : rowchk tab 1686959 6498916958125822 = true := by decide +kernel
theorem tr12 : rowchk tab 1625618 6105489361021896 = true := by decide +kernel
theorem tr13 : rowchk tab 1589805 14019507804162266 = true := by decide +kernel
theorem tr14 : rowchk tab 673326 5876739401511682 = true := by decide +kernel
theorem tr15 : rowchk tab 2571819 6498916958125822 = true := by decide +kernel
theorem tr16 : rowchk tab 2633265 6498916958125822 = true := by decide +kernel
theorem tr17 : rowchk tab 2604434 6498916958125822 = true := by decide +kernel
theorem tr18 : rowchk tab 2669134 8395084900772741 = true := by decide +kernel
theorem tr19 : rowchk tab 2734575 6273439763467644 = true := by decide +kernel
theorem tr20 : rowchk tab 2675218 6498916958125822 = true := by decide +kernel
theorem tr21 : rowchk tab 2638414 17050165598342956 = true := by decide +kernel
theorem tr22 : rowchk tab 3591695 6020384583866714 = true := by decide +kernel
theorem tr23 : rowchk tab 3654155 5084429597983860 = true := by decide +kernel
theorem tr24 : rowchk tab 3623474 7693768277009333 = true := by decide +kernel
theorem tr25 : rowchk tab 3687889 9843712952395627 = true := by decide +kernel
theorem tr26 : rowchk tab 3751441 9862043872964361 = true := by decide +kernel
theorem tr27 : rowchk tab 3718671 26768336606084464 = true := by decide +kernel
theorem tr28 : rowchk tab 3682769 6498916958125822 = true := by decide +kernel
theorem tr29 : rowchk tab 3524111 5805090756572731 = true := by decide +kernel
theorem tr30 : rowchk tab 2506351 6498916958125822 = true := by decide +kernel

theorem all_tab (p : ℕ → ℕ → Bool) : tab.all p =
  (p 2506351 6498916958125822
   && ((p 673326 5876739401511682
   && ((p 540306 6498916958125822
   && ((p 506448 11840859871179916
   && ((p 474638 11564637638633066
   && (t0.all p && t1.all p))
   && (p 510578 6498916958125822
   && (t2.all p && t3.all p))))
   && (p 574128 5496574663140002
   && ((p 569870 5876739401511682
   && (t4.all p && t5.all p))
   && (p 607726 8235883347619065
   && (t6.all p && t7.all p))))))
   && (p 1589805 14019507804162266
   && ((p 1555886 5994404326394619
   && ((p 1522191 8441028166609716
   && (t8.all p && t9.all p))
   && (p 1560110 5962999525200142
   && (t10.all p && t11.all p))))
   && (p 1625618 6105489361021896
   && ((p 1621393 6498916958125822
   && (t12.all p && t13.all p))
   && (p 1686959 6498916958125822
   && (t14.all p && t15.all p))))))))
   && (p 3524111 5805090756572731
   && ((p 2638414 17050165598342956
   && ((p 2604434 6498916958125822
   && ((p 2571819 6498916958125822
   && (t16.all p && t17.all p))
   && (p 2633265 6498916958125822
   && (t18.all p && t19.all p))))
   && (p 2675218 6498916958125822
   && ((p 2669134 8395084900772741
   && (t20.all p && t21.all p))
   && (p 2734575 6273439763467644
   && (t22.all p && t23.all p))))))
   && (p 3682769 6498916958125822
   && ((p 3623474 7693768277009333
   && ((p 3591695 6020384583866714
   && (t24.all p && t25.all p))
   && (p 3654155 5084429597983860
   && (t26.all p && t27.all p))))
   && (p 3718671 26768336606084464
   && ((p 3687889 9843712952395627
   && (t28.all p && t29.all p))
   && (p 3751441 9862043872964361
   && (t30.all p && t31.all p)))))))))) := rfl

/-- **The certificate.** -/
theorem cert : tab.all (rowchk tab) = true := by
  rw [all_tab]
  simp only [tc0, tc1, tc2, tc3, tc4, tc5, tc6, tc7, tc8, tc9, tc10, tc11, tc12, tc13, tc14, tc15, tc16, tc17, tc18, tc19, tc20, tc21, tc22, tc23, tc24, tc25, tc26, tc27, tc28, tc29, tc30, tc31, tr0, tr1, tr2, tr3, tr4, tr5, tr6, tr7, tr8, tr9, tr10, tr11, tr12, tr13, tr14, tr15, tr16, tr17, tr18, tr19, tr20, tr21, tr22, tr23, tr24, tr25, tr26, tr27, tr28, tr29, tr30, Bool.and_self]

end YangMills.TrackMM
