module

public import Proof.Certificates.H30.B20.UData
public import Proof.Certificates.H30.B20.UEnv
public import Proof.Certificates.H30.B20.UNear0
public import Proof.Certificates.H30.B20.UNear1
public import Proof.Certificates.H30.B20.UNear2
public import Proof.Certificates.H30.B20.UNear3
public import Proof.Certificates.H30.B20.UNear4
public import Proof.Certificates.H30.B20.UP1_0
public import Proof.Certificates.H30.B20.UP1_1
public import Proof.Certificates.H30.B20.UP1_2
public import Proof.Certificates.H30.B20.UP1_3
public import Proof.Certificates.H30.B20.UP1_4
public import Proof.Certificates.H30.B20.UExc0
public import Proof.Certificates.H30.B20.UExc1
public import Proof.Certificates.H30.B20.UExc2
public import Proof.Certificates.H30.B20.UExc3
public import Proof.Certificates.H30.B20.UExc4
public import Proof.Certificates.H30.B20.UExc5
public import Proof.Certificates.H30.B20.UExc6
public import Proof.Certificates.H30.B20.UExc7
public import Proof.Certificates.H30.B20.UExc8
public import Proof.Certificates.H30.B20.UExc9
public import Proof.Certificates.H30.B20.UExc10
public import Proof.Certificates.H30.B20.UExc11
public import Proof.Certificates.H30.B20.UExc12
public import Proof.Certificates.H30.B20.UCands0
public import Proof.Certificates.H30.B20.UCands1
public import Proof.Certificates.H30.B20.UCands2
public import Proof.Certificates.H30.B20.UIvs0
public import Proof.Certificates.H30.B20.UIvs1
public import Proof.Certificates.H30.B20.UIvs2
public import Proof.Certificates.H30.B20.UIvs3
public import Proof.Certificates.H30.B20.UIvs4
public import Proof.Certificates.H30.B20.UIvs5
public import Proof.Certificates.H30.B20.UIvs6
public import Proof.Certificates.H30.B20.UIvs7
public import Proof.Certificates.H30.B20.UIvs8
public import Proof.Certificates.H30.B20.UIvs9
public import Proof.Certificates.H30.B20.UIvs10
public import Proof.Certificates.H30.B20.UIvs11
public import Proof.Certificates.H30.B20.UIvs12
public import Proof.Certificates.H30.B20.UIvs13
public import Proof.Certificates.H30.B20.UIvs14
public import Proof.Certificates.H30.B20.UIvs15
public import Proof.Certificates.H30.B20.UIvs16
public import Proof.Certificates.H30.B20.UIvs17
public import Proof.Certificates.H30.B20.UIvs18
public import Proof.Certificates.H30.B20.UIvs19
public import Proof.Certificates.H30.B20.UIvs20
public import Proof.Certificates.H30.B20.UIvs21
public import Proof.Certificates.H30.B20.UIvs22
public import Proof.Certificates.H30.B20.UIvs23
public import Proof.Certificates.H30.B20.UIvs24
public import Proof.Certificates.H30.B20.UIvs25
public import Proof.Certificates.H30.B20.UIvs26
public import Proof.Certificates.H30.B20.UIvs27
public import Proof.Certificates.H30.B20.UIvs28
public import Proof.Certificates.H30.B20.UIvs29
public import Proof.Certificates.H30.B20.UIvs30
public import Proof.Certificates.H30.B20.UIvs31
public import Proof.Certificates.H30.B20.UIvs32
public import Proof.Certificates.H30.B20.UIvs33
public import Proof.Certificates.H30.B20.UIvs34
public import Proof.Certificates.H30.B20.UIvs35
public import Proof.Certificates.H30.B20.UIvs36
public import Proof.Certificates.H30.B20.UIvs37
public import Proof.Certificates.H30.B20.UIvs38

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h30_b20_ok : checkUnifiedCert 160 40 30 20 17 10 130687 cert_h30_b20 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h30_b20_ok envDelta_h30_b20_ok exactN6_h30_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h30_b20_0_ok excTabs_h30_b20_1_ok) excTabs_h30_b20_2_ok) excTabs_h30_b20_3_ok) excTabs_h30_b20_4_ok) excTabs_h30_b20_5_ok) excTabs_h30_b20_6_ok) excTabs_h30_b20_7_ok) excTabs_h30_b20_8_ok) excTabs_h30_b20_9_ok) excTabs_h30_b20_10_ok) excTabs_h30_b20_11_ok) excTabs_h30_b20_12_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append nearTabs_h30_b20_0_ok nearTabs_h30_b20_1_ok) nearTabs_h30_b20_2_ok) nearTabs_h30_b20_3_ok) nearTabs_h30_b20_4_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append p1Tabs_h30_b20_0_ok p1Tabs_h30_b20_1_ok) p1Tabs_h30_b20_2_ok) p1Tabs_h30_b20_3_ok) p1Tabs_h30_b20_4_ok)
    (list_all_append (list_all_append deltaCands_h30_b20_0_ok deltaCands_h30_b20_1_ok) deltaCands_h30_b20_2_ok)
    cover_h30_b20_ok
    (list_all_imp (checkInterval_of_fast fastAux_h30_b20_ok) (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_0_ok (list_all_append intervals_h30_b20_1_ok intervals_h30_b20_2_ok)) (list_all_append intervals_h30_b20_3_ok (list_all_append intervals_h30_b20_4_ok intervals_h30_b20_5_ok))) (list_all_append (list_all_append intervals_h30_b20_6_ok (list_all_append intervals_h30_b20_7_ok intervals_h30_b20_8_ok)) (list_all_append intervals_h30_b20_9_ok (list_all_append intervals_h30_b20_10_ok intervals_h30_b20_11_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_12_ok (list_all_append intervals_h30_b20_13_ok intervals_h30_b20_14_ok)) (list_all_append intervals_h30_b20_15_ok (list_all_append intervals_h30_b20_16_ok intervals_h30_b20_17_ok))) (list_all_append (list_all_append intervals_h30_b20_18_ok (list_all_append intervals_h30_b20_19_ok intervals_h30_b20_20_ok)) (list_all_append intervals_h30_b20_21_ok (list_all_append intervals_h30_b20_22_ok intervals_h30_b20_23_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_24_ok (list_all_append intervals_h30_b20_25_ok intervals_h30_b20_26_ok)) (list_all_append intervals_h30_b20_27_ok (list_all_append intervals_h30_b20_28_ok intervals_h30_b20_29_ok))) (list_all_append (list_all_append intervals_h30_b20_30_ok (list_all_append intervals_h30_b20_31_ok intervals_h30_b20_32_ok)) (list_all_append intervals_h30_b20_33_ok (list_all_append intervals_h30_b20_34_ok intervals_h30_b20_35_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_36_ok (list_all_append intervals_h30_b20_37_ok intervals_h30_b20_38_ok)) (list_all_append intervals_h30_b20_39_ok (list_all_append intervals_h30_b20_40_ok intervals_h30_b20_41_ok))) (list_all_append (list_all_append intervals_h30_b20_42_ok (list_all_append intervals_h30_b20_43_ok intervals_h30_b20_44_ok)) (list_all_append intervals_h30_b20_45_ok (list_all_append intervals_h30_b20_46_ok intervals_h30_b20_47_ok)))))) (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_48_ok (list_all_append intervals_h30_b20_49_ok intervals_h30_b20_50_ok)) (list_all_append intervals_h30_b20_51_ok (list_all_append intervals_h30_b20_52_ok intervals_h30_b20_53_ok))) (list_all_append (list_all_append intervals_h30_b20_54_ok (list_all_append intervals_h30_b20_55_ok intervals_h30_b20_56_ok)) (list_all_append intervals_h30_b20_57_ok (list_all_append intervals_h30_b20_58_ok intervals_h30_b20_59_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_60_ok (list_all_append intervals_h30_b20_61_ok intervals_h30_b20_62_ok)) (list_all_append intervals_h30_b20_63_ok (list_all_append intervals_h30_b20_64_ok intervals_h30_b20_65_ok))) (list_all_append (list_all_append intervals_h30_b20_66_ok (list_all_append intervals_h30_b20_67_ok intervals_h30_b20_68_ok)) (list_all_append intervals_h30_b20_69_ok (list_all_append intervals_h30_b20_70_ok intervals_h30_b20_71_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_72_ok (list_all_append intervals_h30_b20_73_ok intervals_h30_b20_74_ok)) (list_all_append intervals_h30_b20_75_ok (list_all_append intervals_h30_b20_76_ok intervals_h30_b20_77_ok))) (list_all_append (list_all_append intervals_h30_b20_78_ok (list_all_append intervals_h30_b20_79_ok intervals_h30_b20_80_ok)) (list_all_append intervals_h30_b20_81_ok (list_all_append intervals_h30_b20_82_ok intervals_h30_b20_83_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_84_ok (list_all_append intervals_h30_b20_85_ok intervals_h30_b20_86_ok)) (list_all_append intervals_h30_b20_87_ok (list_all_append intervals_h30_b20_88_ok intervals_h30_b20_89_ok))) (list_all_append (list_all_append intervals_h30_b20_90_ok (list_all_append intervals_h30_b20_91_ok intervals_h30_b20_92_ok)) (list_all_append intervals_h30_b20_93_ok (list_all_append intervals_h30_b20_94_ok intervals_h30_b20_95_ok))))))) (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_96_ok (list_all_append intervals_h30_b20_97_ok intervals_h30_b20_98_ok)) (list_all_append intervals_h30_b20_99_ok (list_all_append intervals_h30_b20_100_ok intervals_h30_b20_101_ok))) (list_all_append (list_all_append intervals_h30_b20_102_ok (list_all_append intervals_h30_b20_103_ok intervals_h30_b20_104_ok)) (list_all_append intervals_h30_b20_105_ok (list_all_append intervals_h30_b20_106_ok intervals_h30_b20_107_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_108_ok (list_all_append intervals_h30_b20_109_ok intervals_h30_b20_110_ok)) (list_all_append intervals_h30_b20_111_ok (list_all_append intervals_h30_b20_112_ok intervals_h30_b20_113_ok))) (list_all_append (list_all_append intervals_h30_b20_114_ok (list_all_append intervals_h30_b20_115_ok intervals_h30_b20_116_ok)) (list_all_append intervals_h30_b20_117_ok (list_all_append intervals_h30_b20_118_ok intervals_h30_b20_119_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_120_ok (list_all_append intervals_h30_b20_121_ok intervals_h30_b20_122_ok)) (list_all_append intervals_h30_b20_123_ok (list_all_append intervals_h30_b20_124_ok intervals_h30_b20_125_ok))) (list_all_append (list_all_append intervals_h30_b20_126_ok (list_all_append intervals_h30_b20_127_ok intervals_h30_b20_128_ok)) (list_all_append intervals_h30_b20_129_ok (list_all_append intervals_h30_b20_130_ok intervals_h30_b20_131_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_132_ok (list_all_append intervals_h30_b20_133_ok intervals_h30_b20_134_ok)) (list_all_append intervals_h30_b20_135_ok (list_all_append intervals_h30_b20_136_ok intervals_h30_b20_137_ok))) (list_all_append (list_all_append intervals_h30_b20_138_ok (list_all_append intervals_h30_b20_139_ok intervals_h30_b20_140_ok)) (list_all_append intervals_h30_b20_141_ok (list_all_append intervals_h30_b20_142_ok intervals_h30_b20_143_ok)))))) (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_144_ok (list_all_append intervals_h30_b20_145_ok intervals_h30_b20_146_ok)) (list_all_append intervals_h30_b20_147_ok (list_all_append intervals_h30_b20_148_ok intervals_h30_b20_149_ok))) (list_all_append (list_all_append intervals_h30_b20_150_ok (list_all_append intervals_h30_b20_151_ok intervals_h30_b20_152_ok)) (list_all_append intervals_h30_b20_153_ok (list_all_append intervals_h30_b20_154_ok intervals_h30_b20_155_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_156_ok (list_all_append intervals_h30_b20_157_ok intervals_h30_b20_158_ok)) (list_all_append intervals_h30_b20_159_ok (list_all_append intervals_h30_b20_160_ok intervals_h30_b20_161_ok))) (list_all_append (list_all_append intervals_h30_b20_162_ok (list_all_append intervals_h30_b20_163_ok intervals_h30_b20_164_ok)) (list_all_append intervals_h30_b20_165_ok (list_all_append intervals_h30_b20_166_ok intervals_h30_b20_167_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_168_ok (list_all_append intervals_h30_b20_169_ok intervals_h30_b20_170_ok)) (list_all_append intervals_h30_b20_171_ok (list_all_append intervals_h30_b20_172_ok intervals_h30_b20_173_ok))) (list_all_append (list_all_append intervals_h30_b20_174_ok (list_all_append intervals_h30_b20_175_ok intervals_h30_b20_176_ok)) (list_all_append intervals_h30_b20_177_ok (list_all_append intervals_h30_b20_178_ok intervals_h30_b20_179_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_180_ok (list_all_append intervals_h30_b20_181_ok intervals_h30_b20_182_ok)) (list_all_append intervals_h30_b20_183_ok (list_all_append intervals_h30_b20_184_ok intervals_h30_b20_185_ok))) (list_all_append (list_all_append intervals_h30_b20_186_ok (list_all_append intervals_h30_b20_187_ok intervals_h30_b20_188_ok)) (list_all_append (list_all_append intervals_h30_b20_189_ok intervals_h30_b20_190_ok) (list_all_append intervals_h30_b20_191_ok intervals_h30_b20_192_ok)))))))))

end leanSphincs.Security.Unified
